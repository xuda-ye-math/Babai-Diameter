import BabaiDiameter.Dimension.Scale

/-! The logarithmic displacement threshold used for counting products. -/
set_option autoImplicit false
namespace BabaiDiameter.Motion
open Real

noncomputable def kappa (d : ℝ) := max 1 (log (2*d)^5)

theorem log_twenty {x : ℝ} (h : 1 ≤ x) :
    log x ^ 20 ≤ 20^20*x := by
  have le := add_one_le_exp (log x / 20)
  have eq : exp (log x / 20)^20 = x := by
    rw [← exp_nat_mul,Nat.cast_ofNat,mul_div_cancel₀ _ (by norm_num),exp_log (by linarith)]
  have step : log x ≤ 20*exp (log x/20) := by linarith only [le]
  have up := pow_le_pow_left₀ (log_nonneg h) step 20
  rwa [mul_pow,eq] at up

set_option maxRecDepth 4096 in
theorem threshold {d H : ℝ} (dp : 1 ≤ d) (dh : d ≤ H) (big : 10^460 ≤ H) :
    10^210*(kappa d)^2 ≤ H := by
  unfold kappa
  rcases le_total (log (2*d)^5) 1 with small | large
  · rw [max_eq_left small,one_pow,mul_one]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 210 ≤ 460)).trans big
  rw [max_eq_right large,← pow_mul]
  apply le_of_sq_le_sq _ (by linarith only [dp,dh])
  rw [mul_pow,← pow_mul (log (2*d))]
  have up := log_twenty (show 1 ≤ 2*d by linarith only [dp])
  rw [sq H]
  apply le_trans _ (mul_le_mul_of_nonneg_right big (by linarith only [dp,dh] : 0 ≤ H))
  have step := up.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left dh
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
  apply (mul_le_mul_of_nonneg_left step (by positivity : 0 ≤ ((10:ℝ)^210)^2)).trans
  rw [← mul_assoc,← mul_assoc]
  rw [show (460:ℕ) = 230 + 230 by rfl,pow_add]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [dp,dh])

end BabaiDiameter.Motion
