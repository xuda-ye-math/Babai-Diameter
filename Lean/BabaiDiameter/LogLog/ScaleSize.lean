import BabaiDiameter.LogLog.Parameters
import BabaiDiameter.Foundations.Balls

/-! Uniform control of the logarithmic group size by the model scale. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Scales
open Real Vtlean.NonVN
variable (s : Scales)

theorem W_large : 10^10 ≤ s.W := s.large.trans (s.q_le.trans s.ℓ_le)
theorem ℓ_large : 10^10 ≤ s.ℓ := s.large.trans s.q_le

theorem W_le_logP : s.W ≤ log s.P := by
  apply le_trans _ s.Plo
  exact (le_mul_of_one_le_left s.Wp.le (one_le_pow₀ s.q1)).trans
    (le_mul_of_one_le_right (mul_nonneg (pow_nonneg s.qp.le _) s.Wp.le) s.ℓ1)

theorem W_le_P : s.W ≤ (s.P : ℝ) := by
  linarith only [s.W_le_logP,log_le_sub_one_of_pos s.Pp]

theorem P_large : 10^10 ≤ (s.P : ℝ) := s.W_large.trans s.W_le_P
theorem P1 : 1 ≤ (s.P : ℝ) := by linarith only [s.P_large]
theorem logY : log (s.a.Y : ℝ) = s.W * log 2 := by
  unfold Mark.Y envelope W
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]

theorem Yp : 0 < (s.a.Y : ℝ) := by unfold Mark.Y envelope; positivity
theorem Y_bound : (s.a.Y : ℝ) ≤ s.P := by
  rw [← log_le_log_iff s.Yp s.Pp,s.logY]
  exact (mul_le_of_le_one_right s.Wp.le (by linarith [log_two_lt_d9])).trans s.W_le_logP

theorem X_bound : (s.a.X : ℝ) ≤ s.P :=
  ((le_mul_of_one_le_left (by positivity : (0:ℝ) ≤ s.a.X) (show (1:ℝ) ≤ 2 by norm_num)).trans
    (envelope_bounds s.a.x_ge).1).trans s.Y_bound

theorem count_bound : (countStep s.a.X : ℝ) * (2 * (2 * (s.P:ℝ)^3)) ≤ (s.P:ℝ)^5 := by
  have h := countStep_le (show (0:ℝ) ≤ s.a.X by positivity)
  have b : (countStep s.a.X : ℝ) * 4 ≤ (s.P:ℝ)^2 := by
    nlinarith only [h,s.X_bound,s.P_large]
  linarith only [mul_le_mul_of_nonneg_right b (pow_nonneg s.Pp.le 3)]

theorem ball_gap {c : ℕ} (h : 2*(c:ℝ) ≤ s.q^4) :
    ¬ ∀ x, x ∈ ball s.a.A ((s.P : ℝ)^c) := by
  intro full
  have a := s.large_diameter (Nat.cast_nonneg c) h
  rw [rpow_natCast] at a
  exact a.not_ge ((Vtlean.FiniteSimple.diam_le_iff s.a.good.generates (by positivity)).mpr full)

theorem loglogP_upper : log (log (s.P : ℝ)) ≤ 2*s.ℓ := by
  have qp := s.qp
  have ep := s.ℓp
  have h : 2 * s.q^6 * s.ℓ ≤ s.W := by
    have a : 2*s.q^6*s.ℓ ≤ s.ℓ*s.ℓ^6*s.ℓ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith only [s.ℓ_large]) (pow_le_pow_left₀ qp.le s.q_le 6)
          (pow_nonneg qp.le _) ep.le) ep.le
    exact a.trans (by convert s.ℓpow (n:=8) (by decide) using 1; ring)
  have b : log (s.P : ℝ) ≤ s.W ^ 2 := by
    linarith only [s.Phi,mul_le_mul_of_nonneg_right h s.Wp.le]
  simpa only [log_pow,Nat.cast_ofNat,s.logW] using
    log_le_log (s.Wp.trans_le s.W_le_logP) b

end BabaiDiameter.LogLog.Scales
