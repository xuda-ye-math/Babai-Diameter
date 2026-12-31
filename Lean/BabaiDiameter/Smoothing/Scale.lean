import BabaiDiameter.Smoothing.Regular
import BabaiDiameter.Walk.Minimizer
import BabaiDiameter.Walk.Comparison
import BabaiDiameter.Walk.Excess

/-! Quantitative costs at the auxiliary smoothing scale. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real
variable {k X Q : ℝ}

noncomputable def smoothingScale (k X : ℝ) := exp (196 * (k*log X))

theorem smoothingScale_eq (k X : ℝ) : smoothingScale k X = radiusScale k X ^ 196 := by
  rw [smoothingScale,radiusScale,← exp_nat_mul,Nat.cast_ofNat]

noncomputable def smoothingCost (Q : ℝ) := 1+2/Q^4

theorem smoothingCost_lower (Q : ℝ) : 1 ≤ smoothingCost Q :=
  le_add_of_nonneg_right (by positivity)

theorem smoothingCost_upper (hq : 2 ≤ Q) : smoothingCost Q ≤ 2 := by
  have qp : 1 ≤ Q := by linarith
  have le := div_le_one_of_le₀ (hq.trans (le_self_pow₀ qp (by decide : 4 ≠ 0)))
    (by positivity)
  unfold smoothingCost
  linarith

namespace Regime
variable (reg : Regime k X)
include reg

theorem scale_two : 2 ≤ radiusScale k X := by linarith only [reg.scale_large]

theorem smooth_large : 1 < smoothingScale k X :=
  one_lt_exp_iff.mpr (mul_pos (by norm_num) reg.parameter_positive)

theorem smooth_lt : smoothingScale k X < walkScale k X := by
  rw [walkScale,smoothingScale,exp_lt_exp]
  linarith only [reg.parameter_positive]

theorem smooth_cost_le :
    (1 - smoothingScale k X / walkScale k X)⁻¹ ≤ smoothingCost (radiusScale k X) := by
  let Q := radiusScale k X
  have q2 : 2 ≤ Q := reg.scale_two
  have qp : 1 < Q := by linarith
  have le := q2.trans (le_self_pow₀ qp.le (by decide : 4 ≠ 0))
  have eq : smoothingScale k X / walkScale k X = 1/Q^4 := by
    rw [walkScale_eq,smoothingScale_eq]
    change Q^196/Q^200 = _
    field_simp
  rw [eq,smoothingCost]
  change (1-1/Q^4)⁻¹ ≤ 1+2/Q^4
  have pos : 0 < 1-1/Q^4 := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  rw [inv_le_iff_one_le_mul₀ pos]
  field_simp
  linarith only [le]

end Regime

end BabaiDiameter
