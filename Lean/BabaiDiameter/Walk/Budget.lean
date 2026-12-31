import BabaiDiameter.Energy.Error
import BabaiDiameter.Energy.Grid
import BabaiDiameter.Walk.Occupation

/-! The lifetime, density and entropy budgets used at a selected index. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real

noncomputable def pathBudget (k X : ℝ) := walkScale k X * X^12

namespace Regime
variable {k X : ℝ} (reg : Regime k X) {j : ℕ}
include reg

theorem walkScale_pos : 0 < walkScale k X := zero_lt_one.trans reg.walkScale_large
theorem pathBudget_pos : 0 < pathBudget k X := mul_pos reg.walkScale_pos (pow_pos reg.positive _)

theorem pathBudget_min : 2*walkScale k X ≤ pathBudget k X := by
  rw [mul_comm]
  have high := le_self_pow₀ reg.xpos (by decide : 12 ≠ 0)
  exact mul_le_mul_of_nonneg_left (by linarith [reg.large] : 2 ≤ X^12) reg.walkScale_pos.le

end Regime

end BabaiDiameter
