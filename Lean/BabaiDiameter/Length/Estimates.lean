import BabaiDiameter.Length.Budgets

/-! A quotient of logarithmic order quadratic in log n is small enough
for the induction when n is large. -/
set_option autoImplicit false
namespace BabaiDiameter.Length
open Real

theorem suborder {t : ℝ} (big : 1000 < t) : 1 + 2*(10*t^2) < exp t := by
  have h : (t/3)^3 ≤ (exp (t/3))^3 :=
    pow_le_pow_left₀ (by linarith) (by linarith only [add_one_le_exp (t/3)]) _
  rw [← exp_nat_mul,Nat.cast_ofNat,show 3*(t/3) = t by ring] at h
  have a : 1 ≤ t^2 := one_le_pow₀ (by linarith)
  linarith only [h,a,mul_lt_mul_of_pos_right big (by linarith : 0 < t^2)]

theorem double_log {t y : ℝ} (big : 1000 < t) (p : 0 ≤ y) (le : y ≤ 10*t^2) :
    1 + log (1+y) ≤ t/20 := by
  have tp : 0 < t := by linarith
  have h := log_le_sub_one_of_pos (show 0 < t/100 by positivity)
  rw [log_div tp.ne' (by norm_num)] at h
  have s : log 100 ≤ 7 := by
    have a := log_le_log (by norm_num : (0:ℝ) < 100) (by norm_num : (100:ℝ) ≤ 2^7)
    rw [log_pow,Nat.cast_ofNat] at a
    linarith only [a,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have a := log_le_log (show 0 < 1+y by linarith)
    (show 1+y ≤ 11*t^2 by linarith only [le,one_le_pow₀ (n:=2) (show 1 ≤ t by linarith)])
  rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat] at a
  linarith only [a,big,h,s,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<11)]

end BabaiDiameter.Length
