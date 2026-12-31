import BabaiDiameter.LogLog.DepthGraph
import BabaiDiameter.LogLog.DepthTrajectory
import BabaiDiameter.LogLog.DepthPermTree

/-! Label a short nontrivial tree by differences and retain its nontriviality
throughout the cells determined by a single trajectory. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth
open Real Subgroup Vtlean.NonVN
open scoped commutatorElement

def diff {G : Type} [Group G] [DecidableEq G] (E : Finset G) :=
  (E ×ˢ E).image fun p => p.1⁻¹*p.2

theorem mem_diff {G : Type} [Group G] [DecidableEq G] {E : Finset G} {x : G} :
    x ∈ diff E ↔ ∃ a ∈ E, ∃ b ∈ E, a⁻¹*b = x := by
  rw [diff,Finset.mem_image]
  constructor
  · rintro ⟨⟨a,b⟩,h,rfl⟩
    exact ⟨a,(Finset.mem_product.mp h).1,b,(Finset.mem_product.mp h).2,rfl⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩

theorem ball_closure {G : Type} [Group G] {T : Finset G} {r : ℝ} {x : G}
    (h : x ∈ ball T r) : x ∈ closure (T:Set G) := by
  obtain ⟨w,letters,_,rfl⟩ := (mem_ball_iff (le_max_right r 0)).mp
    (ball_mono (le_max_left r 0) h)
  apply Subgroup.list_prod_mem
  intro y hy
  exact (letters y hy).elim (fun t => subset_closure t)
    (fun t => (Subgroup.inv_mem_iff _).mp (subset_closure t))

theorem tree_ball {G : Type} [Group G] {T : Finset G} {r : ℝ} (nn : 0 ≤ r)
    {n : ℕ} (f : Bits n → G) (short : ∀ w, f w ∈ ball T r) :
    tree f ∈ ball T (r*4^n) := by
  induction n with
  | zero => rw [tree,pow_zero,mul_one]; exact short _
  | succ n ih =>
    have hn : 0 ≤ r*4^n := by positivity
    rw [tree]
    apply ball_mono _ ((wordBalls T).commutator hn hn
      (ih (fun w => f (Fin.cons false w)) (fun _ => short _))
      (ih (fun w => f (Fin.cons true w)) (fun _ => short _)))
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem Image.leaf_eq {s : Scales} {G : Type} [Group G] [DecidableEq G]
    {F : Finset G} {k : ℕ} (p : Image s F k) {E : Finset G}
    (sub : E ⊆ F) (incl : diff E ⊆ F) (g : Equiv.Perm p.I)
    {x y : G} (hx : x ∈ E) (hy : y ∈ E) :
    leaf p.σ g x y = g*p.σ (x⁻¹*y)*g⁻¹ := by
  have a := subset_ball p.law.radius (sub hx)
  have b := subset_ball p.law.radius (sub hy)
  have c := subset_ball p.law.radius (incl (mem_diff.mpr ⟨x,hx,y,hy,rfl⟩))
  rw [leaf,p.law.mul _ (mem_ball_inv a) _ b c,p.law.inv a,← mul_assoc]

theorem Image.plants {s : Scales} {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {F : Finset G} {k : ℕ} (p : Image s F k) (E : Finset G)
    (sub : E ⊆ F) (incl : diff E ⊆ F) {m j : ℕ}
    (lo : 10^10*(32:ℝ)^j*log s.P ≤ m) (ms : (m:ℝ) ≤ s.P) (small : (4:ℝ)^j ≤ s.P)
    (non : Layers.term (closure (p.σ '' (↑(diff E):Set G))) j ≠ ⊥) :
    let T := (diff E).image p.σ
    let L := (1+2*(j:ℝ)*m)*4^j
    ∃ g : Bits j → Equiv.Perm p.I, (∀ w, g w ∈ ball T ((j:ℝ)*m)) ∧
      ∃ a b : Bits j → List (p.I × p.I),
        (∀ w, (a w).length ≤ 4^j ∧ (b w).length ≤ 4^j ∧
          (cell p.σ E (a w)).Nonempty ∧ (cell p.σ E (b w)).Nonempty) ∧
        ∀ x y : Bits j → G, (∀ w, x w ∈ cell p.σ E (a w)) →
          (∀ w, y w ∈ cell p.σ E (b w)) →
          let z := tree (fun w => leaf p.σ (g w) (x w) (y w))
          z ≠ 1 ∧ z ∈ ball T L := by
  intro T L
  have smaller : T ⊆ F.image p.σ := Finset.image_subset_image incl
  have invariant (g) (hg : g ∈ closure (T:Set (Equiv.Perm p.I))) :=
    p.inv g (closure_mono (Finset.coe_subset.mpr smaller) hg)
  have survive : Layers.term (closure (T:Set (Equiv.Perm p.I))) j ≠ ⊥ := by
    unfold T
    rwa [Finset.coe_image]
  obtain ⟨z,hz,ne⟩ := perm_tree T p.w p.nn p.mass invariant s.P_large p.dim p.size
    (fun g hg => p.move g (ball_mono_set smaller hg)) lo ms small survive
  obtain ⟨f,hf,rfl⟩ := label_tree hz
  have labels (w : Bits j) : ∃ g ∈ ball T ((j:ℝ)*m), ∃ x ∈ E, ∃ y ∈ E,
      leaf p.σ g x y = f w := by
    obtain ⟨a,ha,g,hg,eq⟩ := hf w
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_diff.mp hd
    exact ⟨g,hg,x,hx,y,hy,(p.leaf_eq sub incl g hx hy).trans eq⟩
  choose g hg x hx y hy eq using labels
  have live : tree (fun w => leaf p.σ (g w) (x w) (y w)) ≠ 1 := by
    rw [show (fun w => leaf p.σ (g w) (x w) (y w)) = f from funext eq]
    exact ne
  obtain ⟨a,b,h,still⟩ := trajectory p.σ E g x y hx hy live
  refine ⟨g,hg,a,b,h,?_⟩
  intro u v hu hv
  refine ⟨still u v hu hv, tree_ball (by positivity : 0 ≤ 1+2*(j:ℝ)*m) _ ?_⟩
  intro w
  have left := (mem_cell.mp (hu w)).1
  have right := (mem_cell.mp (hv w)).1
  have letter : p.σ ((u w)⁻¹*v w) ∈ T :=
    Finset.mem_image_of_mem _ (mem_diff.mpr ⟨_,left,_,right,rfl⟩)
  rw [p.leaf_eq sub incl _ left right]
  apply ball_mono _ ((wordBalls T).conjugate (by positivity : 0 ≤ (j:ℝ)*m) zero_le_one
    (hg w) (subset_ball le_rfl letter))
  exact le_of_eq (by ring)

end BabaiDiameter.LogLog.Depth
