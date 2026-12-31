import BabaiDiameter.LogLog.DepthRootFixed

/-! Split the leaf addresses and use the fixing criterion in the root-counting estimate. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth
open Real Subgroup Vtlean.NonVN

namespace Image

theorem plant_count {s : Scales} {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {F : Finset G} {k : ℕ} (p : Image s F k) (E : Finset G) (sub : E ⊆ F)
    {a i r t n : ℕ} (ap : 1 ≤ a) (it : 3*a+Length.total (10*(1+log s.P)^2) ≤ i)
    (cover : k ≤ a*t) (tp : 1 ≤ t) (fit : 10^5*(i+t) ≤ r)
    {ζ : ℝ} (zp : 0 ≤ ζ) (tiny : ∀ c : ℕ, c^8 ≤ 2^r → (c:ℝ)*ζ ≤ 1/20)
    (ext : ∀ g : Equiv.Perm p.I, (∀ y, p.w (g y) = p.w y) →
      ∀ u v : List (p.I × p.I), u.length ≤ 4^(r+i)+n → v.length ≤ 4^(r+i)+n →
        (cell p.σ E u).Nonempty → (cell p.σ E v).Nonempty →
        (∑ h, if (∃ x ∈ cell p.σ E u, ∃ y ∈ cell p.σ E v,
          p.σ x (g⁻¹ h) = p.σ y (g⁻¹ h)) then 0 else p.w h) ≤ ζ)
    (g : Bits (r+i) → Equiv.Perm p.I)
    (mem : ∀ w, g w ∈ closure (↑(F.image p.σ):Set (Equiv.Perm p.I)))
    (u v : Bits (r+i) → List (p.I × p.I))
    (init : ∀ l, (u l).length ≤ 4^(r+i) ∧ (v l).length ≤ 4^(r+i) ∧
      (cell p.σ E (u l)).Nonempty ∧ (cell p.σ E (v l)).Nonempty)
    {L : ℝ} (nn : 0 ≤ L) (le : L ≤ (s.P:ℝ)^20)
    (live : ∀ x y : Bits (r+i) → G, (∀ w, x w ∈ cell p.σ E (u w)) →
      (∀ w, y w ∈ cell p.σ E (v w)) →
      let z := tree (fun w => leaf p.σ (g w) (x w) (y w))
      z ≠ 1 ∧ z ∈ ball (F.image p.σ) L) :
    Real.sqrt ((2:ℝ)^r)*n/20 ≤ log ((ball F L).card:ℝ) := by
  let Z := (ball (F.image p.σ) L).erase 1
  have move (z) (hz : z ∈ Z) : 1/10 ≤ ∑ h, if z h = h then 0 else p.w h := by
    obtain ⟨nz,hz⟩ := Finset.mem_erase.mp hz
    exact p.move _ (ball_mono le hz) nz
  let e : Bits r × Bits i ≃ Bits (r+i) := Fin.appendEquiv r i
  apply le_trans _ (p.log_ball nn le Z (Finset.erase_subset _ _))
  apply count_roots p.σ E p.w p.nn p.mass (n:=n) (d:=4^(r+i)) tp fit
    (g ∘ e) (u ∘ e) (v ∘ e) (fun l => init (e l)) zp tiny
    (fun l => ext _ (p.inv _ (mem (e l)))) Z move
  intro x y hx hy
  have lab (z : Bits r × Bits i → G) (a : Bits (r+i) → List (p.I × p.I))
      (hz : ∀ w, z w ∈ cell p.σ E ((a ∘ e) w)) (w) :
      (z ∘ e.symm) w ∈ cell p.σ E (a w) := by
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hz (e.symm w)
  have left := lab x u hx
  have right := lab y v hy
  refine ⟨_, Finset.mem_erase.mpr (live _ _ left right), ?_⟩
  intro h q agree
  apply p.root_fixed ap it cover g mem _ _
    (fun w => sub (mem_cell.mp (left w)).1) (fun w => sub (mem_cell.mp (right w)).1) h q
  intro b hb c
  change p.σ (x (e.symm (e (b,c)))) ((g (e (b,c)))⁻¹ h) =
    p.σ (y (e.symm (e (b,c)))) ((g (e (b,c)))⁻¹ h)
  rw [Equiv.symm_apply_apply]
  exact agree (b,c) hb

end Image
end BabaiDiameter.LogLog.Depth
