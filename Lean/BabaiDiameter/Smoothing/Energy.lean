import BabaiDiameter.Smoothing.Scale

/-! Commutator estimates for the common smoothed matrix. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real

theorem UnitaryAction.resolvent_bound {G I : Type*} [Group G] [Fintype G]
    [Fintype I] [DecidableEq I] (U : UnitaryAction G I) (μ : Law G)
    {a F : ℝ} (ha : 1 < a) (large : 2 ≤ a) {A : Matrix I I ℂ} (le : A.frobeniusNorm ≤ F) :
    U.actionEnergy μ (U.resolvent μ ha A) ≤ 4 * F^2 / a := by
  rw [le_div_iff₀ (zero_lt_one.trans ha)]
  linarith only [U.resolvent_energy μ ha A,pow_le_pow_left₀ (frobeniusNorm_nonneg _) le 2,
    mul_le_mul_of_nonneg_right large (U.actionEnergy_nonneg μ (U.resolvent μ ha A))]

end BabaiDiameter
