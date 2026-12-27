import BabaiDiameter.Conclusion.Interval
import BabaiDiameter.Dimension.Scale

/-! The original radius already has sufficiently small growth for the second application. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real Matrix
variable {k X : ℝ}

namespace Regime
variable (h : Regime k X)
include h

theorem ll_squared : log (log X)^2 ≤ 10000*log X := by
  linarith only [pow_le_pow_left₀ h.loglog_nonneg log_log_bound 2,
    h.allowance_bound (n:=2) (by norm_num)]

theorem first_width : 1+12*log (log X) ≤ 5*log X := by
  linarith only [h.ll_squared,sq_nonneg (log (log X)-20000),h.log_high]

theorem growth_small :
    ((log X)^6) ^ (log (log X)/(10^5*(k*log X))) ≤ 1+1/10^6 := by
  have lp := h.log_pos
  have up := h.parameter_positive
  rw [rpow_def_of_pos (by positivity),log_pow,Nat.cast_ofNat]
  apply le_trans (b := exp (1/10^7))
  · rw [exp_le_exp,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [h.ll_squared,h.parameter_bounds.1,lp]
  · rw [show exp (1/10^7) = (exp (-(1/10^7)))⁻¹ by rw [exp_neg,inv_inv],
      inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith only [add_one_le_exp (-(1/10^7))]

end Regime

namespace Critical
variable {G : Type*} [Group G] [Fintype G] {S : Finset G} {v : G → ℝ}
  (h : Critical k X S v)
include h

theorem original_volume [Nontrivial G] :
    log ((dispBall v ((log X)^6)).card:ℝ) ≤ log (S.card:ℝ) + log (S.card:ℝ)/10^6 := by
  apply (h.growth _ (by linarith only [h.regime.log_six] : (1:ℝ) ≤ (log X)^6)).trans
  exact (mul_le_mul_of_nonneg_left h.regime.growth_small h.optimal.1.positive.le).trans_eq
    (by ring)

theorem width_fit [IsSimpleGroup G] (large : 10^132 ≤ k) {K : ℝ} (kp : 0 ≤ K)
    (fit : 12*K ≤ k) : K*(1+12*log (log X))*log X ≤ log (S.card:ℝ) := by
  apply le_trans _ (h.initial_volume large)
  have pos := h.regime.log_pos
  have ll := h.regime.loglog_nonneg
  linarith only [mul_le_mul_of_nonneg_right fit (mul_nonneg pos.le ll),
    mul_le_mul_of_nonneg_right fit pos.le,mul_nonneg kp pos.le]

end Critical
end BabaiDiameter
