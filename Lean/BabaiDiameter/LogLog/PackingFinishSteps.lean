import BabaiDiameter.LogLog.PackingFinishStack

/-! Use one more list of conjugates between the two commutator arrays
to ensure that the last array centralizes its own domain. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Real Subgroup Finset
open scoped Classical commutatorElement
namespace Finish

variable {G : Type} [Group G] [Fintype G] {V : BallSystem G} {E : Finset G}
  {m : ℕ} {v s r L : ℝ}

namespace Stack
variable (d : Stack V v r m L)

variable {X : Finset G}

theorem second (e : Pool V E)
    (c : ∀ u ∈ E, ∀ x ∈ d.B 8, ∀ z ∈ d.B 8, Commute u ⁅x,z⁆)
    (xs : X ⊆ d.B 0) (xc : X.card ≤ m) :
    ∃ Y : Finset G, Pool V Y ∧ log (E.card:ℝ) ≤ log (Y.card:ℝ) + L ∧
      ∀ a ∈ Y, ∀ b ∈ Y, ∀ x ∈ X, ∀ z ∈ d.B 3, Commute ⁅a⁻¹*b,x⁆ z := by
  obtain ⟨Z,zs,zc,test⟩ := d.sample 4 (by decide)
  let f (y : G) (x : X) (z : Z) := ⁅y*(x:G)*y⁻¹,(z:G)⁆
  have cost : log ((E.image f).card:ℝ) ≤ L := by
    refine d.arrays (A:=↥X) (B:=↥Z) (by rw [Fintype.card_coe]; omega)
      (by rw [Fintype.card_coe]; omega) E e.ne e.sub Subtype.val Subtype.val f
      (fun i => d.radius (by decide) (xs i.property))
      (fun j => d.radius (by decide) (zs j.property)) (.inr (fun _ _ _ => rfl)) ?_
    intro y hy x z
    have u := d.shift 0 (by decide) y (d.long (e.sub hy)) _ (xs x.property)
    have a := d.nest (by decide : 1 ≤ 8) (by decide) u
    have b := d.nest (by decide : 4 ≤ 8) (by decide) (zs z.property)
    have com := d.central _ (d.nest (by decide : 8 ≤ 16) le_rfl a)
      _ (d.nest (by decide : 8 ≤ 16) le_rfl b)
    exact ⟨fun i => com _ (d.nest (by decide : 0 ≤ 16) le_rfl (xs i.property)),
      fun j => com _ (d.nest (by decide : 4 ≤ 16) le_rfl (zs j.property)),
      fun g hg => (c g hg _ a _ b).symm⟩
  obtain ⟨Y,pool,_,bound,rep⟩ := e.refineFiber f cost
  refine ⟨Y,pool,bound,?_⟩
  intro u hu w hw x hx
  obtain ⟨a,ha,b,hb,eq,h⟩ := rep u hu w hw
  rw [h]
  exact d.advance (e.sub ha) (e.sub hb) (xs hx) test
    (fun z hz => congrFun (congrFun eq ⟨x,hx⟩) ⟨z,hz⟩)

theorem third (e : Pool V E)
    (c : ∀ a ∈ E, ∀ b ∈ E, ∀ x ∈ X, ∀ z ∈ d.B 3, Commute ⁅a⁻¹*b,x⁆ z)
    (xs : X ⊆ d.B 0) :
    ∃ Y : Finset G, Pool V Y ∧ log (E.card:ℝ) ≤ log (Y.card:ℝ) + L ∧
      ∀ u ∈ Y, ∀ x ∈ X, (∀ z ∈ X, Commute ⁅u,x⁆ z) ∧ ∀ g ∈ Y, Commute ⁅u,x⁆ g := by
  let S : Set G := {u | ∃ a ∈ E, ∃ b ∈ E, ∃ x ∈ X, ⁅a⁻¹*b,x⁆ = u}
  have parts (u : G) (hu : u ∈ S.toFinset) : ∃ x ∈ d.B 1, ∃ z ∈ d.B 1, u = x*z := by
    obtain ⟨a,ha,b,hb,x,hx,rfl⟩ := Set.mem_toFinset.mp hu
    exact ⟨_,d.shift 0 (by decide) _ (d.long (e.pair a ha b hb)) x (xs hx),_,
      d.nest (by decide : 0 ≤ 1) (by decide) ((d.basic 0 (by decide)).2.2 x (xs hx)),
      commutatorElement_def _ _⟩
  have sub : S.toFinset ⊆ V.sets (4*r) := by
    intro u hu
    obtain ⟨x,hx,z,hz,rfl⟩ := parts u hu
    have rn : 0 ≤ r := by linarith only [d.lower]
    exact V.mono (by linarith only [rn] : r+r ≤ 4*r)
      (V.mul rn rn (d.radius (by decide) hx) (d.radius (by decide) hz))
  have comm : ∀ g ∈ V.sets (v/2), ∀ h ∈ V.sets (v/2), ∀ u ∈ S.toFinset,
      ∀ w ∈ S.toFinset, Commute (g*u*g⁻¹) (h*w*h⁻¹) := by
    intro g hg h hh u hu w hw
    obtain ⟨a,ha,b,hb,x,hx,rfl⟩ := Set.mem_toFinset.mp hu
    have step (z : G) (hz : z ∈ d.B 2) : Commute (g*⁅a⁻¹*b,x⁆*g⁻¹) z := by
      have eq := (c a ha b hb x hx _ (d.shift 2 (by decide) _ (V.inv hg) z hz)).conj g
      rw [show g*(g⁻¹*z*(g⁻¹)⁻¹)*g⁻¹ = z by group] at eq
      exact eq
    obtain ⟨y,hy,z,hz,rfl⟩ := parts w hw
    rw [show h*(y*z)*h⁻¹ = (h*y*h⁻¹)*(h*z*h⁻¹) by group]
    exact (step _ (d.shift 1 (by decide) h hh y hy)).mul_right
      (step _ (d.shift 1 (by decide) h hh z hz))
  obtain ⟨Y,pool,cost,rep,center⟩ := e.centralize d.lower d.short d.conj S.toFinset sub comm
  refine ⟨Y,pool,cost,?_⟩
  intro u hu x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := rep u hu
  exact ⟨fun z hz => c a ha b hb x hx z (d.nest (by decide : 0 ≤ 3) (by decide) (xs hz)),
    fun g hg => (center g hg _ (Set.mem_toFinset.mpr ⟨a,ha,b,hb,x,hx,rfl⟩)).symm⟩

omit [Fintype G] in
theorem fourth (e : Pool V E) (c : ∀ u ∈ E, ∀ x ∈ X, (∀ z ∈ X, Commute ⁅u,x⁆ z) ∧
      ∀ g ∈ E, Commute ⁅u,x⁆ g)
    (xs : X ⊆ d.B 0) (xc : X.card ≤ m)
    (test : ∀ g ∈ V.sets (10*r), (∀ x ∈ X, Commute g x) → ∀ x ∈ d.B 0, Commute g x) :
    ∃ Y : Finset G, Pool V Y ∧ log (E.card:ℝ) ≤ log (Y.card:ℝ) + L ∧
      ∀ u ∈ Y, ∀ w ∈ Y, Commute u w := by
  let f (y : G) (_ : Unit) (x : X) := ⁅y,(x:G)⁆
  have cost : log ((E.image f).card:ℝ) ≤ L := by
    refine d.arrays (A:=Unit) (B:=↥X) (by rw [Fintype.card_unit]; omega)
      (by rw [Fintype.card_coe]; omega) E e.ne e.sub (fun _ => 1) Subtype.val f
      (fun _ => V.one (by linarith only [d.lower]))
      (fun j => d.radius (by decide) (xs j.property)) (.inl (fun _ _ _ => rfl)) ?_
    intro y hy i x
    obtain ⟨a,b⟩ := c y hy _ x.property
    exact ⟨fun _ => Commute.one_right _,fun j => a _ j.property,b⟩
  obtain ⟨Y,pool,unit,bound,rep⟩ := e.refineFiber f cost
  have center (u : G) (hu : u ∈ Y) : ∀ x ∈ d.B 0, Commute u x := by
    refine test u (V.mono (by linarith only [d.lower] : 2 ≤ 10*r) (pool.sub hu)) ?_
    intro x hx
    obtain ⟨a,_,b,_,eq,h⟩ := rep 1 unit u hu
    rw [inv_one,one_mul] at h
    rw [h]
    exact diff_comm (congrFun (congrFun eq ()) ⟨x,hx⟩)
  exact ⟨Y,pool,bound,fun u hu w hw => d.pairs u (pool.sub hu) (center u hu)
    w (pool.sub hw) (center w hw)⟩

end Stack
end Finish
end BabaiDiameter.LogLog.Packing
