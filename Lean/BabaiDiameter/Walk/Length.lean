import BabaiDiameter.Walk.Minimizer
import BabaiDiameter.Walk.Comparison
import BabaiDiameter.Walk.Excess

/-! A single step is short except on an event small enough for the longest walk. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real Vtlean.NonVN

theorem Regime.long_path_bound {k X b : ℝ} (h : Regime k X) (hb : b ≤ X^8) :
    exp (b - X^12/2) ≤ 1 / radiusScale k X ^ 1000 := by
  rw [radiusScale,← exp_nat_mul,Nat.cast_ofNat,one_div,← exp_neg,exp_le_exp]
  have t : 3000 ≤ X^4 := by
    linarith only [h.large,le_self_pow₀ h.xpos (by decide : 4 ≠ 0)]
  linarith only [hb,h.parameter_bounds.2,mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ X^8),
    pow_le_pow_right₀ h.xpos (by decide : 2 ≤ 8),sq_nonneg X]

end BabaiDiameter
