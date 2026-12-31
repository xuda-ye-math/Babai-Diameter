import BabaiDiameter.LogLog.FrozenRefineBlocks
import BabaiDiameter.LogLog.ShiftSpaceFixed

/-! A short nonzero fixed vector for the two alternatives of the character tests. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Frozen
open scoped Classical

variable {G I J C : Type} [Group G] {V : BallSystem G} {Z R j n : ℕ}
  {H B : Subgroup G} {l : G → ℝ}
attribute [local instance] additiveComm

variable [Fintype I] [DecidableEq I] [Fintype (ambient B)]
  {M : ambient B → Matrix I I ℂ} {e : I → J} {σ : ambient B → Equiv.Perm J}
  {norm : H ≤ Subgroup.normalizer (B : Set G)} {τ : FreeGroup (Fin n) →* H}
variable [Nonempty I] [Fintype J] [DecidableEq J] [IsMulCommutative B]
  (a : BlockData V Z B M e σ)
  (geom : Geometry V l) (d : WordData V Z norm (reading norm σ) (block_mass e) τ)

include a geom d in
theorem BlockData.fixed [Finite G] [Nontrivial B] (large : 10^10 ≤ Z) (lo : 100 ≤ R)
    (slow : R^4000 ≤ Z) (size : Real.log (Nat.card G) ≤ (Z:ℝ)) (dim : Fintype.card I ≤ R)
    (P : Set (Additive B →+ AddCircle (1:ℝ)))
    (test : ∀ y : Additive B, (∀ χ ∈ P, ‖χ y‖ < 1/8) → l y.toMul.val ≤ (Z:ℝ)^276)
    (caseSplit : P = ∅ ∨ ((∀ y, (∀ χ ∈ P, χ y = 0) → y = 0) ∧
      ∃ X₀ : Set (Additive B), AddSubgroup.closure X₀ = ⊤ ∧
        (∀ x ∈ X₀, l x.toMul.val ≤ (Z:ℝ)^277) ∧
        ∀ x ∈ X₀, ∀ χ ∈ P, ∀ h ∈ H, l h ≤ 2*(Z:ℝ)^96 →
          ∀ y : Additive B, y.toMul.val = h⁻¹*x.toMul.val*h → ‖χ y‖ ≤ (Z:ℝ)⁻¹^40)) :
    ∃ y : Additive B, y ≠ 0 ∧ l y.toMul.val ≤ (Z:ℝ)^276 ∧
      (∀ u, induced norm τ u y = y) ∧ ∀ χ ∈ P, ‖χ y‖ ≤ (Z:ℝ)⁻¹^40 := by
  obtain ⟨Q,cg,fin,b,onto,card,fix,mass⟩ := d.quotients
  have few := (Fintype.card_le_of_surjective e a.action.onto).trans dim
  have ble (i : J) : Nat.card (Q i)^100 ≤ Z :=
    slow_power lo slow ((card i).trans few) (by decide)
  have diff := a.no_diff geom d large b fix
  rcases caseSplit with empty | ⟨sep,X₀,gen,init,tests⟩
  · have short (y : Additive B) : l y.toMul.val ≤ (Z:ℝ)^276 :=
      test y (by simp [empty])
    have full (y : Additive B) : l y.toMul.val ≤ (Z:ℝ)^280 :=
      (short y).trans (pow_le_pow_right₀ a.action.toChart.one (by decide))
    suffices ∃ y : Additive B, y ≠ 0 ∧ ∀ u, induced norm τ u y = y by
      obtain ⟨y,ne,h⟩ := this
      exact ⟨y,ne,short y,h,by simp [empty]⟩
    apply short_subgroup large (induced norm τ) (induced_mul norm τ) (induced_one norm τ)
      d.comm Q b onto ble (block_mass e) (block_mass_nonneg e) mass
    intro x bad low runs
    apply diff x bad low
    intro i hi
    obtain ⟨u,y,len,one,eq⟩ := runs i hi
    exact ⟨u,y,len,one,full y,eq⟩
  · have low : 2 ≤ R^4 := by
      apply (show 2 ≤ R by omega).trans
      exact le_self_pow₀ (by omega) (by decide)
    have le : (R^4)^1000 ≤ Z := by
      rw [← pow_mul,show 4*1000 = 4000 by decide]
      exact slow
    have count : Fintype.card (Fin n) ≤ 4*Z := by rw [Fintype.card_fin]; exact d.count
    exact shift_fixed P X₀ (induced norm τ) (induced_mul norm τ) (induced_one norm τ)
      d.comm (additive_size B size) gen sep (d.small geom tests) large low le count Q b onto
      ble (block_mass e) (block_mass_nonneg e) mass (block_mass_sum e).ge
      (fun x => l x.toMul.val) geom.zero (fun x y => geom.subadd x.toMul.val y.toMul.val)
      (d.transport geom) test diff (a.relation geom d large lo dim slow init)

end BabaiDiameter.LogLog.Frozen
