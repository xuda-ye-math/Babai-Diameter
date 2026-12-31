import BabaiDiameter.LogLog.BridgeVolumeProduct

/-! The trace threshold forces exponential volume decay in large dimension. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Volume

theorem ratio_decay {ε : ℝ} (he : 0 < ε) (e1 : ε ≤ 1) :
    exp (-500) / (exp (-500) + ε) ≤ exp (-(500*ε)) := by
  have h := convexOn_exp.2 (mem_univ 0) (mem_univ 500) (sub_nonneg.mpr e1) he.le
    (sub_add_cancel (1:ℝ) ε)
  simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at h
  have k : exp (500*ε) ≤ 1 + ε * exp 500 := by
    rw [mul_comm]
    linarith only [h,he]
  rw [exp_neg (500*ε), div_le_iff₀ (by positivity), ← div_eq_inv_mul,
    le_div_iff₀ (exp_pos _), mul_comm]
  apply (mul_le_mul_of_nonneg_right k (exp_pos _).le).trans_eq
  rw [add_mul,one_mul,mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one]

theorem square_decay {ε : ℝ} (he : 0 < ε) (e1 : ε ≤ 1) :
    (1+ε)^2 * (exp (-500)/(exp (-500)+ε)) ≤ exp (-498*ε) := by
  have k : 1 + ε ≤ exp ε := by rw [add_comm]; exact add_one_le_exp _
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) k 2)
    (ratio_decay he e1) (by positivity) (sq_nonneg _)).trans_eq
  rw [sq,← exp_add,← exp_add]
  congr 1
  ring

theorem trace_threshold {N : Scale} {p : ℕ} (too_many : exp 600 * N.J < p * log N.R) :
    50000*N.J/log N.R ≤ p * exp (-500) := by
  have k : 50000 ≤ exp 100 := by
    have h := pow_le_pow_left₀ (by norm_num) (add_one_le_exp 1) 20
    rw [← exp_nat_mul] at h
    exact (by norm_num : (50000:ℝ) ≤ (1+1)^20).trans
      (h.trans (exp_le_exp.mpr (by norm_num)))
  have h : 50000 * exp 500 ≤ exp 600 :=
    (mul_le_mul_of_nonneg_right k (exp_pos _).le).trans_eq
      (by rw [← exp_add]; norm_num)
  rw [div_le_iff₀ N.log_pos, mul_right_comm, exp_neg, ← div_eq_mul_inv,
    le_div_iff₀ (exp_pos _), mul_right_comm]
  exact (mul_le_mul_of_nonneg_right h N.Jp.le).trans too_many.le

end Volume

end BabaiDiameter.LogLog.Bridge
