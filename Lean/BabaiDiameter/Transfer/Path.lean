import BabaiDiameter.Transfer.Angle
import BabaiDiameter.Spectral.Admissible

/-! Both occupation laws have small angle with the previous commutator. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real
variable {k X : ℝ}

namespace Regime
variable (reg : Regime k X)
include reg

theorem minor_room : 100*X^12 ≤ minorWeight k X * radiusScale k X := by
  have xp := reg.positive
  apply le_trans (b:=X^13)
  · rw [pow_succ X 12,mul_comm 100]
    exact mul_le_mul_of_nonneg_left (by linarith [reg.large]) (by positivity)
  rw [minorWeight,radiusScale,← exp_add,← log_le_iff_le_exp (by positivity),log_pow,Nat.cast_ofNat]
  linarith only [reg.parameter_bounds.1,reg.log_pos]

theorem angle_room : 64*X^12 ≤ radiusScale k X := by
  have xp := reg.positive
  apply le_trans _ (reg.dominates_fixed (m:=13) (by norm_num))
  rw [pow_succ X 12,mul_comm 64]
  exact mul_le_mul_of_nonneg_left (by linarith [reg.large]) (by positivity)

theorem smoothing_factor : walkScale k X / radiusScale k X ^ 188 = radiusScale k X ^ 12 := by
  have qp := reg.scale_two
  rw [walkScale_eq]
  field_simp

end Regime

end BabaiDiameter
