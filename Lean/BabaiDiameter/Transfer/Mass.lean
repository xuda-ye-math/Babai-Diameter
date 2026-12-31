import BabaiDiameter.Transfer.Projected

/-! The upper part of the first moment has uniformly small mass. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real
variable {k X : ℝ}

theorem Regime.cut_distance_small (reg : Regime k X) :
    6 * X^6 / radiusScale k X ≤ selectionError k := by
  apply le_trans _ reg.inverse_le_error
  have xp := reg.positive
  rw [div_le_div_iff₀ (show 0 < radiusScale k X from exp_pos _) xp,one_mul]
  apply le_trans _ (reg.dominates_fixed (m:=8) (by norm_num))
  linarith only [mul_le_mul_of_nonneg_right (by linarith [reg.large] : 6 ≤ X)
    (by positivity : 0 ≤ X^7)]

end BabaiDiameter
