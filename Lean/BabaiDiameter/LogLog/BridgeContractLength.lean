import BabaiDiameter.LogLog.BridgeContractBall

/-! The chosen word length makes the square root in the column bound at most the inverse sixth power. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Scale
variable (N : Scale)

def columnLength := ⌈N.R^30⌉₊

theorem columnLength_lo : N.R^30 ≤ (N.columnLength:ℝ) := Nat.le_ceil _

theorem columnLength_pos : 1 ≤ N.columnLength :=
  Nat.cast_pos.mp ((pow_pos N.Rp _).trans_le N.columnLength_lo)

theorem columnLength_hi : (N.columnLength:ℝ) ≤ 2*N.R^30 := by
  have t : (N.columnLength:ℝ) < N.R^30+1 := Nat.ceil_lt_add_one (pow_nonneg N.Rp.le _)
  linarith only [t,one_le_pow₀ N.R1 (n := 30)]

theorem column_variance_first {f : ℝ} (large : N.J ≤ f) :
    (N.columnLength:ℝ) * N.penalty f * √(N.tau f) ≤ 2/N.R^13 := by
  rw [mul_assoc,N.noise_unit large,mul_one_div]
  rw [div_le_div_iff₀ (pow_pos N.Rp _) (pow_pos N.Rp _)]
  apply (mul_le_mul_of_nonneg_right N.columnLength_hi (pow_nonneg N.Rp.le _)).trans
  rw [mul_assoc,←pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ N.R1 (by decide)) (by norm_num)

theorem column_variance_second {f b : ℝ} (large : N.J ≤ f) (bound : b ≤ 2*f) :
    √(N.tau f*b/(N.columnLength:ℝ)) ≤ 2 / N.R^13 := by
  have fp := N.Jp.trans_le large
  have h : N.tau f*b ≤ 2*N.R^4 := by
    apply (mul_le_mul_of_nonneg_left bound (N.tau_pos large).le).trans_eq
    rw [tau,mul_left_comm,div_mul_cancel₀ _ fp.ne']
  apply sqrt_le_iff.mpr
  refine ⟨div_nonneg (by norm_num) (pow_nonneg N.Rp.le _),?_⟩
  apply (div_le_div₀ (by positivity : 0 ≤ 2*N.R^4) h (pow_pos N.Rp _) N.columnLength_lo).trans
  rw [div_pow,← pow_mul, div_le_div_iff₀ (pow_pos N.Rp _) (pow_pos N.Rp _),
    mul_assoc,←pow_add]
  exact mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 2^2) (pow_nonneg N.Rp.le _)

theorem column_width {f b : ℝ} (large : N.J ≤ f) (bound : b ≤ 2*f) :
    √((N.columnLength:ℝ)*N.penalty f*√(N.tau f) + √(N.tau f*b/N.columnLength)) ≤
      1/N.R^6 := by
  apply sqrt_le_iff.mpr
  refine ⟨div_nonneg zero_le_one (pow_nonneg N.Rp.le _),?_⟩
  rw [div_pow,one_pow,←pow_mul]
  have h := N.room_gain (by decide : 12+1 ≤ 13) (by linarith only [N.R_large] : 4 ≤ N.R)
    zero_le_one
  have e := N.column_variance_first large
  have k := N.column_variance_second large bound
  rw [←mul_div_assoc,mul_one] at h
  exact (add_le_add e k).trans (by rw [←add_div,show (2:ℝ)+2 = 4 by norm_num]; exact h)

end Scale

end BabaiDiameter.LogLog.Bridge
