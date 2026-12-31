import BabaiDiameter.LogLog.BridgeContractFamily

/-! Quantitative estimates for the two changes of law. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Scale
variable (N : Scale)

def tau (f : ℝ) := N.R^4/f
def penalty (f : ℝ) := √f/N.R^80
def loss (k f : ℝ) := k/N.tau f + log 2

theorem tau_pos {f : ℝ} (large : N.J ≤ f) : 0 < N.tau f :=
  div_pos (pow_pos N.Rp _) (N.Jp.trans_le large)

theorem penalty_nonneg (f : ℝ) : 0 ≤ N.penalty f :=
  div_nonneg (sqrt_nonneg _) (pow_nonneg N.Rp.le _)

theorem noise_unit {f : ℝ} (large : N.J ≤ f) :
    N.penalty f * √(N.tau f) = 1/N.R^78 := by
  have fp := N.Jp.trans_le large
  have h : √(N.R^4) = N.R^2 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,sqrt_sq (sq_nonneg _)]
  rw [penalty,tau,sqrt_div (pow_nonneg N.Rp.le _),h,div_mul_div_comm,
    mul_comm (√f),mul_div_mul_right _ _ (sqrt_pos.mpr fp).ne']
  rw [show (80:ℕ) = 2+78 by decide,pow_add,←div_div,div_self (pow_pos N.Rp _).ne']

theorem noise_sq {f : ℝ} (large : N.J ≤ f) :
    N.tau f/2 * (N.penalty f)^2 ≤ (1/N.R^78)^2 := by
  rw [← N.noise_unit large,mul_pow,sq_sqrt (N.tau_pos large).le,mul_comm]
  exact mul_le_mul_of_nonneg_left (half_le_self (N.tau_pos large).le) (sq_nonneg _)

theorem noise_total {r : ℝ} (rp : 0 < r) :
    r*(1/N.R^78) + 2*(r/N.R^94) ≤ r/N.R^10 := by
  rw [←mul_div_assoc,mul_one]
  have e := N.room_gain (by decide : 10+1 ≤ 78) (by linarith only [N.R_large] : 3 ≤ N.R) rp.le
  linarith only [e,N.room_mono (by decide : 78 ≤ 94) rp.le]

theorem noise_second {r : ℝ} (rp : 0 < r) :
    3*N.growth*r/N.R^94 ≤ r/N.R^10 := by
  rw [mul_div_assoc,mul_assoc]
  have h := N.room_gain (by decide : 11+1 ≤ 94) N.growth_le rp.le
  have k := N.room_gain (by decide : 10+1 ≤ 11) (by linarith only [N.R_large] : 3 ≤ N.R) rp.le
  linarith only [h,k]

theorem half_room {k r : ℝ} (hk : k ≤ N.R^(0.002:ℝ)) (rp : 0 < r) :
    k*(r/N.R^10)^2 ≤ (r/N.R^7)^2/2 := by
  have v := N.room_gain (by decide : 7+1 ≤ 10) (le_refl N.R) rp.le
  have j := pow_le_pow_left₀ (mul_nonneg N.Rp.le
    (div_nonneg rp.le (pow_nonneg N.Rp.le _))) v 2
  rw [mul_pow] at j
  have t : 2*k ≤ N.R^2 := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_left (N.count_le hk) (by norm_num : (0:ℝ) ≤ 2)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [N.R_large]) N.Rp.le)
  linarith only [j,mul_le_mul_of_nonneg_right t (sq_nonneg (r/N.R^10))]

end Scale

end BabaiDiameter.LogLog.Bridge
