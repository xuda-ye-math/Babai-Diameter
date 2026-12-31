import BabaiDiameter.LogLog.ShiftSpaceBlocksTransport

/-! The normalized dimension of exceptional blocks controls a common group difference. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Finset Matrix Blocks Diagonal

variable {I J G : Type} [Group G] [Fintype I] [Fintype J] [DecidableEq J]
  {V : BallSystem G} {Z : ℕ} {x y : G}

noncomputable def block_mass (e : I → J) (j : J) : ℝ :=
  (dim e j : ℝ) / (Fintype.card I : ℝ)

omit [Fintype J] in
theorem block_mass_nonneg (e : I → J) (j : J) : 0 ≤ block_mass e j := by
  unfold block_mass
  positivity

theorem block_mass_sum [Nonempty I] (e : I → J) : ∑ j, block_mass e j = 1 := by
  unfold block_mass
  rw [← sum_div, ← Nat.cast_sum, dim_sum, div_self]
  exact_mod_cast Fintype.card_ne_zero

namespace BlockShift

theorem weight_bound [Nonempty I] (e : I → J) (bad : Finset J)
    (low : (∑ j ∈ bad, block_mass e j) ≤ 1 / 32) :
    Blocks.weight e (fun j => j ∈ bad) ≤ 1 / 32 * (Fintype.card I : ℝ) := by
  unfold block_mass at low
  rw [← sum_div, div_le_iff₀ (by positivity)] at low
  rw [weight_sum]
  apply le_trans _ low
  have eq := sum_ite_mem univ bad (fun j => (dim e j : ℝ))
  rw [univ_inter] at eq
  rw [← eq]
  exact le_of_eq (sum_congr rfl fun j _ => by by_cases hj : j ∈ bad <;> simp [hj])

theorem outside [Nonempty I] (e : I → J) (bad : Finset J)
    (low : (∑ j ∈ bad, block_mass e j) ≤ 1 / 32) : ∃ j, j ∉ bad := by
  by_contra! inside
  rw [eq_univ_of_forall inside, block_mass_sum] at low
  norm_num at low

theorem short_input (large : 10 ^ 10 ≤ Z) (sx : x ∈ V.sets (2 * (Z : ℝ) ^ 21)) :
    Within V ((Z : ℝ) ^ 300) Z 0 x := by
  have two : 2 ≤ (Z : ℝ) := by exact_mod_cast (show 2 ≤ Z by omega)
  apply V.mono _ sx
  rw [pow_zero, mul_one]
  apply (mul_le_mul_of_nonneg_right two (by positivity : 0 ≤ (Z : ℝ) ^ 21)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by linarith) (by decide)

theorem short_value {n : ℕ} (large : 10 ^ 10 ≤ Z) (le : n ≤ 300)
    (sy : y ∈ V.sets ((Z : ℝ) ^ n)) : Within V ((Z : ℝ) ^ 300) Z 0 y := by
  apply V.mono _ sy
  rw [pow_zero, mul_one]
  exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ Z by omega)) le

end BlockShift

open BlockShift

theorem orbit_differences [DecidableEq I] [Nonempty I] (large : 10 ^ 10 ≤ Z)
    {A : G → Matrix I I ℂ} {e : I → J} {π : G → Equiv.Perm J} {L : Subgroup G}
    (h : Action V ((Z : ℝ) ^ 300) Z L A e π)
    (gap : ∀ g ∈ V.sets ((Z : ℝ) ^ 300 * (Z : ℝ) ^ 300), g ≠ 1 →
      (Fintype.card I : ℝ) ≤ (A g - 1).frobeniusNorm ^ 2)
    (z : G) (bad : Finset J) (low : (∑ j ∈ bad, block_mass e j) ≤ 1 / 32)
    (diff : ∀ j, j ∉ bad → ∃ (x y : G), x ∈ V.sets (2 * (Z : ℝ) ^ 21) ∧
      y ∈ L ∧ y ∈ V.sets ((Z : ℝ) ^ 280) ∧ π x j = j ∧ x⁻¹ * y * x * y⁻¹ = z) : z = 1 := by
  have t := h.toChart
  have approx (j : J) (hj : j ∉ bad) : Within V ((Z : ℝ) ^ 300) Z 3 z ∧
      ∃ w : J → Phase, w j = 0 ∧ (A z - diag e w).opNorm ≤ tiny Z 50 := by
    obtain ⟨x, y, sx, ly, sy, fix, eq⟩ := diff j hj
    obtain ⟨inside, w, near⟩ := difference h (t.mono (short_input large sx) (by decide))
      (short_value large (by decide) sy) ly
    rw [← eq]
    exact ⟨inside, w ∘ π x + -w, by simp [fix], near⟩
  obtain ⟨j, hj⟩ := outside e bad low
  have sz := (approx j hj).1
  have col (i k : I) (hk : e k ∉ bad) : ‖(A z - 1) i k‖ ≤ tiny Z 50 := by
    obtain ⟨_, w, zero, near⟩ := approx (e k) hk
    have b := (norm_apply_le_opNorm _ i k).trans near
    rwa [Matrix.sub_apply, diag_column e zero, ← Matrix.sub_apply] at b
  have upper := localized t (t.unit sz (by decide)) (one_mem _) (fun j => j ∈ bad) col
  by_contra ne
  have lower := gap z (t.mono sz (by decide)) ne
  have eps := (tiny_one t.one (by decide : 0 < 20)).trans
    (one_div_le_one_div_of_le (by norm_num) t.large)
  have pos : 1 ≤ (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  linarith only [upper, lower, weight_bound e bad low, eps, pos]

end BabaiDiameter.LogLog
