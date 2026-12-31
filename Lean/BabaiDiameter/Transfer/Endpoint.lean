import BabaiDiameter.Transfer.Path

/-! Transfer of the real part of the trace from the initial state to the
two endpoint laws. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real
variable {k X : ℝ}

namespace Regime
variable (reg : Regime k X)
include reg

theorem cutError_tiny : cutError k X ^ 2 ≤ 1 / radiusScale k X ^ 7 := by
  have q := reg.scale_two
  have qp : 1 ≤ radiusScale k X := by linarith
  have xp := reg.positive
  rw [cutError_eq]
  field_simp
  exact (reg.dominates_fixed (m:=20) (by norm_num)).trans (le_self_pow₀ qp (by decide))

theorem transfer_room :
    X^9 * (pathBudget k X * (10 * cutError k X ^ 2 * (1 / radiusScale k X ^ 7))) ≤
      (1 / radiusScale k X)^2 := by
  have qp := reg.scale_two
  have xp := reg.positive
  rw [cutError_eq,pathBudget,walkScale_eq]
  field_simp
  have le : 10 * X^41 ≤ radiusScale k X := by
    apply le_trans _ (reg.dominates_fixed (m:=42) (by norm_num))
    rw [pow_succ X 41,mul_comm 10]
    exact mul_le_mul_of_nonneg_left (by linarith [reg.large]) (by positivity)
  linarith only [le]

end Regime

end BabaiDiameter
