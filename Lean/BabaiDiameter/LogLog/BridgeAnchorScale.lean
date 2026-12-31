import BabaiDiameter.LogLog.BridgeAgreement

/-! Comparison of derivative and averaging errors with the orbit scales. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Scale
variable (s : Scale)

theorem R_le_T : s.R ≤ s.T := by
  simpa only [T,power_one] using s.power_mono (by decide : 1 ≤ 1153)

theorem T_one : 1 ≤ s.T := s.R1.trans s.R_le_T

theorem anchor_error :
    10 * exp s.J * exp (-s.J*s.R/8) ≤ exp (-s.J*s.R/100) := by
  have u : 10 ≤ exp 10 := by linarith only [add_one_le_exp 10]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u (exp_nonneg _))
    (exp_nonneg _)).trans
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith only [s.J_half, mul_le_mul_of_nonneg_left s.R_large s.Jp.le]

theorem anchor_small :
    exp (-s.J*s.R/100) ≤ exp (-9 * log s.R/10) := by
  rw [exp_le_exp]
  linarith only [s.log_scale,s.log_pos,mul_le_mul_of_nonneg_right s.J_half s.Rp.le]

theorem anchor_far :
    2 * s.power 1152 ≤ exp (-9 * log s.R/10) * (s.T/4) := by
  have h : 8 ≤ exp (-9*log s.R/10)*s.R := by
    conv_rhs =>
      arg 2
      rw [← exp_log s.Rp]
    rw [← exp_add]
    exact le_trans (by linarith only [s.log_large]) (add_one_le_exp _)
  have b := mul_le_mul_of_nonneg_right h (s.power_pos 1152).le
  rw [mul_assoc,mul_comm s.R,s.power_R] at b
  unfold T
  linarith only [b]

theorem overlap_one : exp (-s.J*s.R/8) ≤ 1 :=
  exp_le_one_iff.mpr (by have := mul_pos s.Jp s.Rp; linarith only [this])

theorem overlap_radius : exp (-s.J*s.R/8) ≤ s.power 1152/2 := by
  have r := s.power_mono (by decide : 1 ≤ 1152)
  rw [s.power_one] at r
  linarith only [s.overlap_one,r,s.R_large]

theorem overlap_derivative : exp (-s.J*s.R/8) ≤ √s.J / s.power 1148 := by
  have b : 2 * s.power 1148 ≤ exp (s.J*s.R/8) := by
    apply le_trans _ s.exponential_margin
    have k : 2 * s.power 1148 ≤ s.power 1149 := by
      apply (mul_le_mul_of_nonneg_right
        (by linarith only [s.R_large] : 2 ≤ s.R) (s.power_pos _).le).trans_eq
      rw [mul_comm, s.power_R]
    exact (k.trans (s.power_mono (by decide : 1149 ≤ 1158))).trans
      (le_mul_of_one_le_right (s.power_pos _).le (le_add_of_nonneg_right s.Jp.le))
  have j : 1/2 ≤ √s.J := le_sqrt_of_sq_le (by linarith only [s.J_half])
  rw [neg_mul,neg_div,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),div_mul_eq_mul_div,
    le_div_iff₀ (s.power_pos _)]
  linarith only [mul_le_mul b j (by norm_num) (exp_nonneg _)]

end Scale

end BabaiDiameter.LogLog.Bridge
