import BabaiDiameter.LogLog.SlenderGramBasis

/-! Bounds for the projected coefficients at the table scale. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real
open scoped ComplexOrder MatrixOrder

namespace Slender
variable {a W f R : ℝ}

theorem residual_bound (wp : 10^30 ≤ W) (large : W ≤ R) (fp : 0 < f)
    (cost : f*a ≤ R^201) :
    √a * (2*(√f/R^240)) ≤ 1/W^40 := by
  have w : 2 ≤ W := by linarith
  have wp' : 0 < W := by linarith
  have rp : 0 < R := wp'.trans_le large
  have one : 1 ≤ R := by linarith
  have big : 2 ≤ R^99 := (w.trans large).trans (le_self_pow₀ one (by decide))
  have q : √(f*a) ≤ R^101 := by
    rw [sqrt_le_iff]
    exact ⟨by positivity, cost.trans (by rw [←pow_mul]; exact pow_le_pow_right₀ one (by decide))⟩
  calc
    _ = 2 * √(f*a) / R^240 := by rw [sqrt_mul fp.le]; ring
    _ ≤ 2 * R^101 / R^240 := by gcongr
    _ ≤ 1 / R^40 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_assoc,←pow_add,
        show (240:ℕ) = 99+(101+40) by decide,pow_add R 99]
      exact mul_le_mul_of_nonneg_right big (by positivity)
    _ ≤ _ := by gcongr

theorem sum_bound (wp : 10^30 ≤ W) : 1/W^40 + 1/W^40 ≤ 1/W^30 := by
  have w : 2 ≤ W := by linarith
  have wp' : 0 < W := by linarith
  have t : 2 ≤ W^10 := w.trans (le_self_pow₀ (by linarith) (by decide))
  rw [←add_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show (40:ℕ) = 10+30 by decide,pow_add,one_add_one_eq_two]
  exact mul_le_mul_of_nonneg_right t (by positivity)

theorem half (wp : 10^30 ≤ W) : 1/W^40 ≤ 1/2 := by
  have w : 2 ≤ W := by linarith
  exact one_div_le_one_div_of_le (by norm_num) (w.trans (le_self_pow₀ (by linarith) (by decide)))

end Slender

end BabaiDiameter.LogLog.Packing
