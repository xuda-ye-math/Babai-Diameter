import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import BabaiDiameter.Models.Separation

/-! Quantitative chord bounds for the principal argument. -/
set_option autoImplicit false
namespace BabaiDiameter.Phases
open Real
variable {a : ℂ}

theorem polar (h : ‖a‖ = 1) : Complex.exp (Complex.I*a.arg) = a := by
  simpa only [h,Complex.ofReal_one,one_mul,mul_one,mul_comm] using Complex.norm_mul_exp_arg_mul_I a

theorem chord (h : ‖a‖ = 1) : 2*|a.arg| ≤ π*‖a-1‖ := by
  have lo : |a.arg/2| ≤ π/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi a) (by norm_num)
  have k := mul_abs_le_abs_sin lo
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_mul_eq_mul_div] at k
  have c := (div_le_iff₀ pi_pos).mp k
  have d := Complex.norm_exp_I_mul_ofReal_sub_one a.arg
  rw [polar h,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at d
  rw [d]
  linarith only [c]

theorem angle_le (h : ‖a‖ = 1) : |a.arg| ≤ 2*‖a-1‖ := by
  linarith only [chord h,mul_le_mul_of_nonneg_right pi_le_four (norm_nonneg (a-1))]

end BabaiDiameter.Phases
