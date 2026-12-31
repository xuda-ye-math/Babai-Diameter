import BabaiDiameter.LogLog.DepthBudgetLengths

/-! Choose enough tests for every centralizer depth. The logarithm of
their number still fits inside the linear height allowance. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth.Budget.Room
open Real
variable {s : Scales} {f β : ℝ} {r i : ℕ} (d : Room s f β r i)
include d

theorem one : 1 ≤ (r:ℝ) := by linarith only [d.wide,s.ℓ1]

theorem log_budget : 10^6*(r:ℝ) ≤ log s.P :=
  d.small.trans (d.size.trans s.W_le_logP)

theorem log_four : log ((4:ℝ)^(r+i)) ≤ 6*(r:ℝ) := by
  rw [log_pow]
  linarith only [d.height,mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)) (Nat.cast_nonneg (r+i))]

theorem four : (4:ℝ)^(r+i) ≤ s.P := by
  rw [← log_le_log_iff (by positivity) s.Pp]
  linarith only [d.log_budget,d.log_four,d.one]

theorem enough : (log s.P)^9 ≤ β := by
  have pos := s.Wp.trans_le s.W_le_logP
  rw [← log_le_log_iff (by positivity) d.bp,log_pow,Nat.cast_ofNat]
  linarith only [s.loglogP_upper,d.mass,d.wide,d.small,s.ℓp]

theorem tests :
    ∃ m : ℕ, 10^10*(32:ℝ)^(r+i)*log s.P ≤ m ∧ (m:ℝ) ≤ s.P ∧
      1 ≤ (m:ℝ) ∧ log (m:ℝ) ≤ 101*r := by
  let m := rounded (100*r)
  have mp : 0 < (m:ℝ) := rounded_pos _
  have lo : 100*(r:ℝ) ≤ log m := rounded_lo _
  have hi : log (m:ℝ) ≤ 101*r := by
    linarith only [d.one,rounded_hi (show 0 ≤ 100*(r:ℝ) by positivity)]
  refine ⟨m,?_,?_,(log_nonneg_iff mp).mp (le_trans (by positivity) lo),hi⟩
  · have pos := s.Wp.trans_le s.W_le_logP
    rw [← log_le_log_iff (by positivity) mp,log_mul (by positivity) pos.ne',
      log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_ofNat]
    have h := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (show (0:ℝ) < 32 by norm_num)) (Nat.cast_nonneg (r+i))
    linarith only [lo,h,d.height,s.loglogP_upper,d.wide,s.ℓ1,
      log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)]
  · rw [← log_le_log_iff mp s.Pp]
    linarith only [hi,d.log_budget,d.one]

end BabaiDiameter.LogLog.Depth.Budget.Room
