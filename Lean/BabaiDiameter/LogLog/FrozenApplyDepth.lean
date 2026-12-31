import BabaiDiameter.LogLog.ExcludeData

/-! Numerical bounds for the derived length and the logarithmic orbit cost. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Freezing
open Vtlean.NonVN Real
open scoped Classical

variable {s : Scales} {R Z n k : ℕ}

theorem Y_one (s : Scales) : 1 ≤ (s.a.Y:ℝ) := by linarith only [s.Y2]

theorem W_le (s : Scales) : s.W ≤ (s.a.Y:ℝ)^2 := by
  have y := s.Y2
  have h := log_le_sub_one_of_pos s.Yp
  rw [s.logY] at h
  apply le_trans _ (show 2*(s.a.Y:ℝ) ≤ (s.a.Y:ℝ)^2 by
    rw [sq]
    exact mul_le_mul_of_nonneg_right y s.Yp.le)
  linarith only [h,mul_le_mul_of_nonneg_left log_two_gt_d9.le s.Wp.le,s.Wp]

theorem total_power (s : Scales) :
    (4:ℝ)^Length.total s.a.Y ≤ (s.a.Y:ℝ)^(10^7) :=
  Length.polynomial (Y_one s) (Exclude.high s).2

theorem total_log (s : Scales) : (Length.total s.a.Y : ℝ) ≤ 10^7*s.W := by
  have fit := log_le_log (by positivity) (total_power s)
  rw [log_pow,log_pow,s.logY,Nat.cast_pow,Nat.cast_ofNat] at fit
  have lower : 1 ≤ log 4 := by
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith only [log_two_gt_d9]
  apply (le_mul_of_one_le_right (Nat.cast_nonneg _) lower).trans
  exact fit.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right s.Wp.le (by linarith only [log_two_lt_d9])) (by positivity))

theorem orbit_constant {a b : ℕ} (fit : 2+a+b*2 ≤ 530) :
    64*(10:ℝ)^a*((10:ℝ)^b)^2 ≤ 10^530 := by
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by norm_num : (64:ℝ) ≤ 10^2) (by positivity)) (by positivity)).trans
  rw [← pow_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) fit

theorem orbit_cost {r : ℝ} (pos : 0 ≤ r) (high : r ≤ 10^252*s.W) :
    64*(Length.total s.a.Y:ℝ)*r^2 ≤ 10^530*s.W^3 := by
  have w := s.Wp
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (total_log s) (by norm_num))
    (pow_le_pow_left₀ pos high 2) (by positivity) (by positivity)).trans
  rw [mul_pow]
  have eq (a b c x : ℝ) : a*(b*x)*(c*x^2) = (a*b*c)*x^3 := by ring
  rw [eq]
  exact mul_le_mul_of_nonneg_right (orbit_constant (by decide : 2+7+252*2 ≤ 530)) (by positivity)

end BabaiDiameter.LogLog.Freezing
