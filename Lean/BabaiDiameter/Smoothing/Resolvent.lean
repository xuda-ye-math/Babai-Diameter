import BabaiDiameter.Smoothing.Average
import BabaiDiameter.Smoothing.Lengths

/-! The geometric resolvent solves a coercive variational problem.
All coefficients below use the actual contracted modulus, with no rank loss. -/
set_option autoImplicit false
namespace BabaiDiameter.UnitaryAction
open Matrix Real
variable {G I : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
  (U : UnitaryAction G I) (μ : Law G) {a : ℝ} (ha : 1 < a)

theorem average_convolve (ν : Law G) (A : Matrix I I ℂ) :
    U.average (convolve μ ν) A = U.average μ (U.average ν A) := by
  apply hs_ext
  intro T
  rw [U.average_hs,U.average_hs,ex_convolve]
  apply μ.ex_congr
  intro g
  rw [U.turn_dual,U.average_hs]
  exact ν.ex_congr fun h => by rw [U.turn_mul,U.turn_dual]

noncomputable def resolvent (ha : 1 < a) (A : Matrix I I ℂ) :=
  U.average (geometric μ ha) A

theorem resolvent_eq (A T : Matrix I I ℂ) :
    hs A T = a * hs (U.resolvent μ ha A) T -
      (a-1) * hs (U.average μ (U.resolvent μ ha A)) T := by
  rw [resolvent,← U.average_convolve,U.average_hs,U.average_hs,scaled_renewal,
    U.turn_one,add_sub_cancel_right]

theorem resolvent_balance (A : Matrix I I ℂ) :
    hs A (U.resolvent μ ha A) = (U.resolvent μ ha A).frobeniusNorm^2 +
      (a-1)/2 * U.actionEnergy μ (U.resolvent μ ha A) := by
  rw [U.resolvent_eq μ ha A,hs_self,U.actionEnergy_eq]
  ring

theorem resolvent_energy (A : Matrix I I ℂ) :
    (a-1)/2 * U.actionEnergy μ (U.resolvent μ ha A) ≤ A.frobeniusNorm^2 := by
  have c := U.average_contraction (geometric μ ha) A
  change (U.resolvent μ ha A).frobeniusNorm ≤ A.frobeniusNorm at c
  have l := mul_le_mul_of_nonneg_left c (frobeniusNorm_nonneg A)
  linarith only [l,U.resolvent_balance μ ha A,hs_le A (U.resolvent μ ha A),
    sq_nonneg (U.resolvent μ ha A).frobeniusNorm]

theorem energy_difference (symm : SymmetricLaw μ) (T V : Matrix I I ℂ) :
    U.actionEnergy μ (T-V) = U.actionEnergy μ T + U.actionEnergy μ V -
      4 * (hs V T - hs (U.average μ V) T) := by
  rw [U.actionEnergy_eq,U.actionEnergy_eq,U.actionEnergy_eq,U.average_sub,sub_hs,hs_sub,hs_sub,
    hs_sub_sq,U.average_dual μ symm T V,hs_comm T V]
  ring

omit [Fintype G] in
noncomputable def functional (a : ℝ) (A T : Matrix I I ℂ) :=
  T.frobeniusNorm^2 + (a-1)/2 * U.actionEnergy μ T - 2 * hs A T

theorem functional_gap (symm : SymmetricLaw μ) (A T : Matrix I I ℂ) :
    let V := U.resolvent μ ha A
    U.functional μ a A T - U.functional μ a A V =
      (T-V).frobeniusNorm^2 + (a-1)/2 * U.actionEnergy μ (T-V) := by
  dsimp only [functional]
  rw [hs_sub_sq,U.energy_difference μ symm,hs_comm T (U.resolvent μ ha A),
    U.resolvent_balance,U.resolvent_eq μ ha A T]
  ring

theorem minimum (symm : SymmetricLaw μ) (A T : Matrix I I ℂ) :
    let V := U.resolvent μ ha A
    (T-V).frobeniusNorm^2 ≤ U.functional μ a A T - U.functional μ a A V := by
  dsimp only
  rw [U.functional_gap μ ha symm]
  exact le_add_of_nonneg_right (mul_nonneg (half_pos (sub_pos.mpr ha)).le
    (U.actionEnergy_nonneg _ _))

end BabaiDiameter.UnitaryAction
