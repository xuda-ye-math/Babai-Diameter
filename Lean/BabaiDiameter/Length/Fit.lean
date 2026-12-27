import BabaiDiameter.Length.Budgets

/-! The elementary and nilpotent parts fit in the global derived length budget. -/
set_option autoImplicit false
namespace BabaiDiameter.Length
open Real
variable {x : ℝ}

theorem rest_fit (p : 0 ≤ x) : 2*x+1 ≤ (2:ℝ)^rest x := by
  rw [add_comm,← log_le_log_iff (by linarith) (by positivity),log_pow]
  have h : 2*log (1+2*x) ≤ rest x := Nat.le_ceil _
  linarith only [h,mul_le_mul_of_nonneg_left Vtlean.NonVN.half_le_log_two
    (Nat.cast_nonneg (α:=ℝ) (rest x))]

theorem budget_fit (p : 0 ≤ x) : phase x + rest x ≤ total x := by
  have a : 0 ≤ log (1+x) := log_nonneg (by linarith)
  have b : 0 ≤ log (1+2*x) := log_nonneg (by linarith)
  have d : log (1+2*x) ≤ 1 + log (1+x) := by
    have lt := log_le_log (by linarith : 0 < 1+2*x) (by linarith : 1+2*x ≤ 2*(1+x))
    rw [log_mul (by norm_num) (by linarith)] at lt
    linarith only [lt,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  unfold total phase rest
  rw [Nat.le_floor_iff (by positivity),Nat.cast_add,Nat.cast_add,Nat.cast_one]
  linarith only [a,d,Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) b),
    Nat.floor_le (mul_nonneg (by norm_num : (0:ℝ) ≤ 10^5) b)]

end BabaiDiameter.Length
