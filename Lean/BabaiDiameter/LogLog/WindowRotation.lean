import BabaiDiameter.LogLog.WindowTails
import BabaiDiameter.Smoothing.Energy

/-! Inversion symmetry cancels the linear displacement of the center.
The remaining bound uses the second moment of the alphabet. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window
open Matrix Real
variable {k X : ℝ}
namespace Run
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ} (h : Run k X S v R A r)

noncomputable def smoothingLaw := geometric h.letters h.reg.smooth_large

theorem smoothing_symmetry : SymmetricLaw h.smoothingLaw :=
  geometric_symmetric h.symmetry _
theorem Selected.conjugation {h : Run k X S v R A r} (s : h.Selected i j m) :
    ConjugationBound h.smoothingLaw s.stepLaw (smoothingCost (radiusScale k X)) := by
  intro f nn
  have reg := h.reg
  exact (s.step_conjugation reg.smooth_large reg.smooth_lt _ nn).trans
    (mul_le_mul_of_nonneg_right reg.smooth_cost_le (Law.ex_nonneg _ _ nn))

namespace Selected
variable {h} (s : h.Selected i j m)

theorem mean_shift :
    (h.smoothingLaw.ex fun d => 2 * (s.center ⬝ᵥ increment s.vector d⁻¹)) ≤
      stepEnergy h.smoothingLaw v := by
  have b := energy_change h.smoothing_symmetry s.vector (-s.center)
  rw [show s.vector + -s.center = v by unfold vector; abel, dotProduct_neg] at b
  have e := h.smoothing_symmetry.ex_inv (fun d => increment s.vector d ⬝ᵥ s.center)
  simp only [dotProduct_comm s.center,Law.ex_const_mul,e,← bias_dot]
  linarith only [b,stepEnergy_nonneg h.smoothingLaw s.vector,
    stepEnergy_nonneg h.smoothingLaw (-s.center),stepEnergy_nonneg h.smoothingLaw v]

theorem variation_rotation (d : G) :
    stepEnergy s.stepLaw (increment s.vector d⁻¹) =
      stepEnergy s.stepLaw (rotateVector d⁻¹ s.vector) - s.value +
        s.multiplier * (2 * (s.center ⬝ᵥ increment s.vector d⁻¹)) := by
  have eq := s.variation_eq (increment s.vector d⁻¹)
  rw [show s.vector + increment s.vector d⁻¹ = rotateVector d⁻¹ s.vector from add_sub_cancel _ _] at eq
  linarith only [eq]

variable (small : selectionError k ≤ 1/100)
include small

theorem smoothing_drift :
    s.multiplier * stepEnergy h.smoothingLaw v ≤ s.value / radiusScale k X ^ 4 := by
  have xp := h.reg.positive
  have qp := h.radius_exceeds
  have sm : X^3 * (stepEnergy h.smoothingLaw v * radiusScale k X ^ 4) ≤ l2Norm v ^ 2 := by
    have e := geometric_moment h.letters h.reg.smooth_large h.symmetry v
    have b := mul_le_mul_of_nonneg_right e (pow_nonneg (zero_le_one.trans qp.le) 4)
    conv_rhs at b => rw [mul_right_comm (smoothingScale k X),smoothingScale_eq,← pow_add]
    have l : X^3 * (stepEnergy h.smoothingLaw v * radiusScale k X ^ 4) ≤ 1/100 := by
      apply (mul_le_mul_of_nonneg_left b (pow_nonneg xp.le 3)).trans
      rw [← mul_assoc,show radiusScale k X ^ (196+4) = walkScale k X from (walkScale_eq _ _).symm]
      apply le_trans _ h.mean
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ h.reg.xpos (by decide)) h.reg.walkScale_pos.le) (stepEnergy_nonneg _ _)
    exact l.trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h.near 2))
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos (norm_positive h) 2)
  have a := mul_le_mul_of_nonneg_right (s.multiplier_bound small)
    (mul_nonneg (stepEnergy_nonneg h.smoothingLaw v) (pow_nonneg (zero_le_one.trans qp.le) 4))
  linarith only [a,mul_le_mul_of_nonneg_left sm s.value_nonneg]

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
  linarith only [le,drift,s.smoothing_drift small,div_nonneg s.value_nonneg (by positivity : 0 ≤ radiusScale k X ^ 4)]

end Selected
end Run
end BabaiDiameter.LogLog.Window
