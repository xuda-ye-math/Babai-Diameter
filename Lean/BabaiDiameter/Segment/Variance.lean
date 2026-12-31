import BabaiDiameter.Segment.Short

/-! Retained second moment after the first truncation. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real Radial

theorem Regime.inv_square {k X : ℝ} (reg : Regime k X) :
    1 / (radiusScale k X ^ 700)^2 ≤ selectionError k := by
  apply le_trans _ reg.inverse_le_error
  apply one_div_le_one_div_of_le reg.positive
  rw [← pow_mul]
  exact (show X ≤ radiusScale k X by
    simpa only [pow_one] using reg.dominates_fixed (m:=1) (by norm_num)).trans
      (le_self_pow₀ (by linarith only [reg.scale_large]) (by decide))

end BabaiDiameter
