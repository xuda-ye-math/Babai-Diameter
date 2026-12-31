import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Signed generators test the phases of complex characters. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.ShortSums
open Real Finset

theorem circle_re (x : AddCircle (1 : ℝ)) :
    (x.toCircle : ℂ).re = cos (2 * π * ‖x‖) := by
  refine QuotientAddGroup.induction_on x ?_
  intro t
  change (AddCircle.toCircle (t : AddCircle (1 : ℝ)) : ℂ).re = cos (2 * π * ‖(t : AddCircle (1 : ℝ))‖)
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    UnitAddCircle.norm_eq]
  have h : 2 * π * |t - ↑(round t)| = |2 * π * (t - ↑(round t))| := by
    rw [abs_mul, abs_of_pos (show 0 < 2 * π by positivity)]
  rw [h, cos_abs, mul_sub, mul_comm (2 * π) (↑(round t) : ℝ), cos_sub_int_mul_two_pi]

variable {M : Type*} [AddCommGroup M] [Finite M] (χ : AddChar M ℂ)

/-- Write a complex character as the exponential of an additive circle character. -/
theorem phase :
    ∃ ψ : M →+ AddCircle (1 : ℝ), ∀ x, (χ x).re = cos (2 * π * ‖ψ x‖) := by
  let φ : AddChar M Circle := AddChar.circleEquivComplex.symm χ
  let h := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  let g (x : M) := h.symm (φ x)
  have val (x : M) : (g x).toCircle = φ x := by
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact h.apply_symm_apply (φ x)
  let ψ : M →+ AddCircle (1 : ℝ) := {
    toFun := g
    map_zero' := AddCircle.injective_toCircle one_ne_zero (by
      rw [val, AddChar.map_zero_eq_one, AddCircle.toCircle_zero])
    map_add' := fun x y => AddCircle.injective_toCircle one_ne_zero (by
      rw [val, AddChar.map_add_eq_mul, AddCircle.toCircle_add, val, val]) }
  refine ⟨ψ, fun x => ?_⟩
  rw [← circle_re]
  change (χ x).re = ((g x).toCircle : ℂ).re
  rw [val]
  rfl

theorem cos_gap (x : AddCircle (1 : ℝ)) :
    8 * ‖x‖ ^ 2 ≤ 1 - cos (2 * π * ‖x‖) := by
  have upper := AddCircle.norm_le_half_period 1 (x := x) one_ne_zero
  rw [abs_one] at upper
  have h := le_sin_mul (by positivity : 0 ≤ 2 * ‖x‖) (by linarith)
  rw [show π / 2 * (2 * ‖x‖) = π * ‖x‖ by ring] at h
  rw [mul_assoc, cos_two_mul]
  nlinarith [sin_sq_add_cos_sq (π * ‖x‖), norm_nonneg x]

theorem cos_positive {x : AddCircle (1 : ℝ)} (h : ‖x‖ < 1 / 8) :
    0 ≤ cos (2 * π * ‖x‖) := by
  apply cos_nonneg_of_mem_Icc
  exact ⟨by linarith [pi_pos, mul_nonneg (by positivity : 0 ≤ 2 * π) (norm_nonneg x)],
    by linarith [pi_pos, mul_lt_mul_of_pos_left h pi_pos]⟩

omit [Finite M] in
theorem signed_bound (ψ : M →+ AddCircle (1 : ℝ)) {S : Finset M} {δ : ℝ}
    (bound : ∀ s ∈ S, ‖ψ s‖ ≤ δ) {b : M}
    (span : ∃ c : M → ℤ, (∀ s ∈ S, |c s| ≤ 1) ∧ ∑ s ∈ S, c s • s = b) :
    ‖ψ b‖ ≤ S.card * δ := by
  obtain ⟨c, hc, rfl⟩ := span
  rw [map_sum]
  apply (norm_sum_le _ _).trans
  have h (s : M) (hs : s ∈ S) : ‖ψ (c s • s)‖ ≤ δ := by
    rw [map_zsmul]
    have le : ‖c s‖ ≤ 1 := by
      rw [Int.norm_eq_abs, ← Int.cast_abs]
      exact_mod_cast hc s hs
    exact (norm_zsmul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) le).trans (bound s hs))
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum h

end BabaiDiameter.LogLog.ShortSums
