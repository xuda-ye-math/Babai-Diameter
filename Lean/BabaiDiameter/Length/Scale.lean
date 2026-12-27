import BabaiDiameter.Length.Radius
import BabaiDiameter.Dimension.Models

/-! The polynomial enlargement for local sections fits in one model scale. -/
set_option autoImplicit false
namespace BabaiDiameter.Length
open Real Layers Subgroup
variable {G : Type*} [Group G]

noncomputable def stretch (X : ℝ) := X^(10^7)

variable {k X : ℝ} (h : Regime k X)
include h

theorem scale_le : X ≤ stretch X := le_self_pow₀ h.xpos (by decide)

theorem scale_large : 16 ≤ stretch X := by linarith only [h.large,scale_le h]

theorem scale_cost : (4:ℝ)^total X ≤ stretch X :=
  polynomial h.xpos (by linarith only [h.log_high])

theorem room {n : ℕ} (small : n ≤ 10^10) : stretch X ^ n ≤ radiusScale k X := by
  rw [stretch,← pow_mul]
  exact h.dominates_fixed ((Nat.mul_le_mul_left _ small).trans (by decide))

theorem precision {n : ℕ} (small : n ≤ 10^10) :
    1 / radiusScale k X ^ 9 ≤ 1 / stretch X ^ n := by
  rw [stretch,← pow_mul]
  exact h.precision ((Nat.mul_le_mul_left _ small).trans (by decide))

omit h in
theorem logarithm : log (stretch X) = 10^7 * log X := by
  rw [stretch,log_pow,Nat.cast_pow,Nat.cast_ofNat]

end BabaiDiameter.Length
