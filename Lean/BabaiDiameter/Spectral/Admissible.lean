import BabaiDiameter.Smoothing.Energy
import BabaiDiameter.Spectral.Intertwiner
import BabaiDiameter.Spectral.Extremal

/-! Bounds for both step laws after the spectral cut. The auxiliary
alphabet controls the whole window, hence the same commutator works here. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable def cutError (k X : ℝ) := X^10 / exp (98 * (k * log X))

theorem cutError_eq (k X : ℝ) : cutError k X = X^10 / radiusScale k X ^ 98 := by
  rw [cutError,radiusScale,← exp_nat_mul,Nat.cast_ofNat]

namespace Regime
variable {k X : ℝ} (reg : Regime k X)
include reg

theorem error_positive : 0 < cutError k X := by
  have qp : 0 < radiusScale k X := exp_pos _
  have xp := reg.positive
  rw [cutError_eq]
  positivity

theorem error_square : 80*X^13 / radiusScale k X ^ 196 ≤ cutError k X ^ 2 := by
  have qp : 0 < radiusScale k X := exp_pos _
  have xp := reg.positive
  have big : 80 ≤ X^7 := by
    linarith only [reg.large,le_self_pow₀ reg.xpos (by decide : 7 ≠ 0)]
  rw [cutError_eq]
  field_simp
  exact big

theorem leak_allowance : (⌈4*X⌉₊:ℝ) * cutError k X ≤ 1 / radiusScale k X ^ 6 := by
  have xp := reg.positive
  have qp : 1 ≤ radiusScale k X := by linarith only [reg.scale_two]
  have num : (⌈4*X⌉₊:ℝ) ≤ X^2 := by
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*X),reg.large,
      mul_le_mul_of_nonneg_right reg.large xp.le]
  apply (mul_le_mul_of_nonneg_right num reg.error_positive.le).trans
  rw [cutError_eq]
  field_simp
  exact (reg.dominates_fixed (by norm_num : 12 ≤ 10^20)).trans (le_self_pow₀ qp (by decide))

end Regime

end BabaiDiameter
