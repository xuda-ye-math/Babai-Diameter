import BabaiDiameter.LogLog.BridgeActiveData

/-! Logarithmic and polynomial room at the rounded path scale. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog

open Real Vtlean.NonVN Matrix
open scoped Classical

namespace Bridge.Active
variable (s : Scales)

theorem rad_large : exp (10^6) ≤ (s.R:ℝ) := by
  rw [← le_log_iff_exp_le s.Rp]
  exact (show (10:ℝ)^6 ≤ 10^10 by norm_num).trans
    (s.large.trans (s.q_le.trans s.ℓ_le_J))

theorem rad_four : 4 ≤ (s.R:ℝ) :=
  (show (4:ℝ) ≤ exp (10^6) by linarith only [add_one_le_exp ((10:ℝ)^6)]).trans (rad_large s)

theorem m_pos : 1 ≤ s.m :=
  Nat.cast_pos.mp ((mul_pos s.ℓp s.qp).trans_le s.mlo)

theorem m_room : (s.m:ℝ)+1 ≤ s.W^3 := by
  have b := s.mhi.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul s.ℓ_le (s.q_le.trans s.ℓ_le) s.qp.le s.Wp.le) (by norm_num))
  have k := mul_le_mul_of_nonneg_right (by linarith only [s.W_large] : 3 ≤ s.W) (sq_nonneg s.W)
  linarith only [b,k,one_le_pow₀ s.W1 (n := 2)]

theorem log_room : 10^10 * (s.ℓ*s.q) ≤ s.J := by
  apply le_trans _ s.Jlo
  have h := mul_le_mul_of_nonneg_right s.large (mul_nonneg s.ℓp.le s.qp.le)
  linarith only [h]

theorem log_polynomial : 10^10 * s.ℓ ≤ s.J :=
  (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right s.ℓp.le s.q1)
    (by norm_num : (0:ℝ) ≤ 10^10)).trans (log_room s)

theorem m_short : (s.m:ℝ)^1000 ≤ (s.R:ℝ) := by
  have h : (s.m:ℝ) ≤ s.W^3 := (le_add_of_nonneg_right zero_le_one).trans (m_room s)
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) h 1000).trans
  rw [← log_le_log_iff (pow_pos (pow_pos s.Wp _) _) s.Rp,log_pow,log_pow,s.logW]
  change ↑(1000:ℕ)*(↑(3:ℕ)*s.ℓ) ≤ s.J
  norm_num
  linarith only [log_polynomial s,s.ℓp]

theorem ten_m : (10:ℝ)^s.m ≤ s.R := by
  rw [←log_le_log_iff (by positivity) s.Rp,log_pow]
  change _ ≤ s.J
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10))
    (Nat.cast_nonneg s.m)
  linarith only [h,s.mhi,log_room s,mul_pos s.ℓp s.qp]

theorem list_room : (2:ℝ)^(s.m+1)*s.W^13 ≤ (s.R:ℝ)^(0.002:ℝ) := by
  have p := pow_pos s.Wp 13
  rw [←log_le_log_iff (mul_pos (by positivity) p) (rpow_pos_of_pos s.Rp _),
    log_mul (by positivity) p.ne',log_pow,log_pow,s.logW,log_rpow s.Rp,Nat.cast_succ]
  change _ ≤ 0.002*s.J
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
    (add_nonneg (Nat.cast_nonneg s.m) zero_le_one)
  norm_num
  linarith only [h,s.mhi,log_room s,log_polynomial s,s.ℓ1]

theorem word_room : s.W^5 ≤ (s.R:ℝ)^(0.001:ℝ) := by
  rw [←log_le_log_iff (pow_pos s.Wp _) (rpow_pos_of_pos s.Rp _),
    log_pow,s.logW,log_rpow s.Rp]
  change _ ≤ 0.001*s.J
  norm_num
  linarith only [log_polynomial s,s.ℓp]

end Bridge.Active

end BabaiDiameter.LogLog
