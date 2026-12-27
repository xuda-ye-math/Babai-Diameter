import BabaiDiameter.Smoothing.Scale

/-! Controlling the effect of the auxiliary walk on the shifted center. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real
variable {G : Type*} [Group G] [Fintype G]

theorem shift_inequality (v z : G → ℝ) (hz : l2Norm z ≤ l2Norm v) (d : G) :
    2 * (z ⬝ᵥ increment (v+z) d⁻¹) ≤
      2 * l2Norm v * displacement v d + displacement v d ^ 2 := by
  have eq : z + increment (v+z) d⁻¹ = shiftCenter v z d := by
    funext x
    simp [increment,shiftCenter,rotateVector]
    ring
  have u := pow_le_pow_left₀ (l2Norm_nonneg _) (shiftCenter_norm v z d) 2
  rw [← eq,l2Norm_add_sq_real] at u
  have p : 0 ≤ displacement v d := l2Norm_nonneg _
  linarith only [u,mul_le_mul_of_nonneg_right hz p,sq_nonneg (l2Norm (increment (v+z) d⁻¹))]

namespace FailedWindow.Selected
variable [DecidableEq G] {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : FailedWindow k X S v R A r} (s : h.Selected i j m)

theorem mean_shift :
    (h.smoothingLaw.ex fun d => 2 * (s.center ⬝ᵥ increment s.vector d⁻¹)) ≤
      4 * l2Norm v * (smoothingScale k X * R) := by
  have le : l2Norm s.center ≤ l2Norm v := by linarith only [s.center_small,l2Norm_nonneg v]
  apply le_trans (h.smoothingLaw.ex_mono (shift_inequality v s.center le))
  rw [Law.ex_add,Law.ex_const_mul]
  have up := h.smoothing_steps
  have p := mul_pos (zero_lt_one.trans h.critical.regime.smooth_large) (zero_lt_one.trans_le h.lower)
  unfold stepEnergy at up
  linarith only [mul_le_mul_of_nonneg_left up.1 (l2Norm_nonneg v),up.2,
    mul_le_mul_of_nonneg_right h.smoothing_short p.le]

theorem variation_rotation (d : G) :
    stepEnergy s.stepLaw (increment s.vector d⁻¹) =
      stepEnergy s.stepLaw (rotateVector d⁻¹ s.vector) - s.value +
        s.multiplier * (2 * (s.center ⬝ᵥ increment s.vector d⁻¹)) := by
  have eq := s.variation_eq (increment s.vector d⁻¹)
  rw [show s.vector + increment s.vector d⁻¹ = rotateVector d⁻¹ s.vector from add_sub_cancel _ _] at eq
  linarith only [eq]

variable [IsSimpleGroup G] (small : selectionError k ≤ 1/100)
include small

theorem smoothing_drift :
    s.multiplier * (l2Norm v * (smoothingScale k X * R)) ≤ s.value / radiusScale k X ^ 4 := by
  have vp := norm_positive h
  have qp := h.critical.radius_exceeds
  have rp := zero_lt_one.trans_le h.lower
  have sp := zero_lt_one.trans h.critical.regime.smooth_large
  have le := mul_le_mul_of_nonneg_right (s.multiplier_bound small)
    (by positivity : 0 ≤ smoothingScale k X * R * radiusScale k X ^ 4)
  have up := mul_le_mul_of_nonneg_right h.smoothing_fit s.value_nonneg
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ vp
  linarith only [le,up]

theorem rotation_cost :
    (h.smoothingLaw.ex fun d => stepEnergy s.stepLaw (increment s.vector d⁻¹)) ≤
      6 * s.value / radiusScale k X ^ 4 := by
  simp only [s.variation_rotation,Law.ex_add,Law.ex_sub,Law.ex_const,Law.ex_const_mul]
  have le := conjugate_energy s.conjugation s.vector
  change _ ≤ smoothingCost _ * s.value at le
  have drift := mul_le_mul_of_nonneg_left s.mean_shift s.multiplier_nonneg
  rw [Law.ex_const_mul] at drift
  unfold smoothingCost at le
  rw [add_mul,one_mul,div_mul_eq_mul_div] at le
  rw [mul_div_assoc] at le ⊢
  linarith only [le,drift,s.smoothing_drift small]

end FailedWindow.Selected
end BabaiDiameter
