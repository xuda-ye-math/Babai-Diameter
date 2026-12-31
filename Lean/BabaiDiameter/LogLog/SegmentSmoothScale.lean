import BabaiDiameter.LogLog.SegmentDetect
import BabaiDiameter.LogLog.SegmentLossRank
import BabaiDiameter.LogLog.SegmentLabelScale

/-! The detection and order tests both fit inside the first stalled interval. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge.Segment
open Matrix Real Screen
open scoped Classical ComplexOrder MatrixOrder

namespace Smooth

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}

def height (s : Scales) : ℝ := 1000*s.ℓ

theorem height_pos (s : Scales) : 0 < height s := mul_pos (by norm_num) s.ℓp

theorem height_le (s : Scales) : height s ≤ s.W := by
  have c : 1000 ≤ s.ℓ := by linarith only [s.ℓ_large]
  exact (mul_le_mul_of_nonneg_right c s.ℓp.le).trans (by rw [← sq]; exact s.ℓpow (by decide))

theorem low (r : Rates s) : r.d.K ≤ height s :=
  ((Label.settings r).trans (r.Aq.trans s.q_le)).trans
    (le_mul_of_one_le_left s.ℓp.le (by norm_num))

theorem toll (r : Rates s) : r.d.K*height s ≤ s.q*s.ℓ := by
  rw [height,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [r.d.large,r.ka,r.Aq]) s.ℓp.le

theorem setup (a : Segment x) (w : World s) (r : Rates s) : r.d.K*height s^2 ≤ x.base := by
  apply (mul_le_mul (Label.short r) (pow_le_pow_left₀ (height_pos s).le (height_le s) 2)
    (sq_nonneg _) s.Wp.le).trans
  rw [← pow_succ']
  exact (pow_le_pow_right₀ s.W1 (by decide : 3 ≤ 80)).trans (Label.entropy w a.big)

theorem headroom (s : Scales) : 10^6*s.ℓ ≤ s.J :=
  (mul_le_mul_of_nonneg_right ((by linarith only [s.large] : 10^6 ≤ s.q).trans
    (le_self_pow₀ s.q1 (by decide : 2 ≠ 0))) s.ℓp.le).trans s.Jlo

theorem high (s : Scales) : 100*height s ≤ s.J := by
  rw [height]
  linarith only [headroom s,s.ℓp]

theorem fit (s : Scales) : s.W^300*1 ≤ (s.R:ℝ)^(0.001:ℝ) := by
  rw [mul_one,← log_le_log_iff (pow_pos s.Wp _) (rpow_pos_of_pos s.Rp _),log_pow,
    Nat.cast_ofNat,s.logW,log_rpow s.Rp]
  change 300*s.ℓ ≤ 0.001*s.J
  linarith only [headroom s,s.ℓp]

theorem test (s : Scales) : height s^6*1 ≤ s.W^300*1 :=
  mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (height_pos s).le (height_le s) _).trans
    (pow_le_pow_right₀ s.W1 (by decide))) zero_le_one

theorem precision (s : Scales) : 1/(s.R:ℝ)^148 ≤ 1/s.W^1000 := by
  have l : s.W^1000 ≤ s.R := by
    rw [← log_le_log_iff (pow_pos s.Wp _) s.Rp,log_pow,Nat.cast_ofNat,s.logW]
    change 1000*s.ℓ ≤ s.J
    linarith only [headroom s,s.ℓp]
  have h (k : ℕ) (hk : s.W^k ≤ s.R) : 1/(s.R:ℝ)^148 ≤ 1/s.W^k :=
    one_div_le_one_div_of_le (pow_pos s.Wp k) (hk.trans (le_self_pow₀ s.R1 (by decide)))
  exact h 1000 l

theorem coefficient (s : Scales) : 3*exp (-height s) ≤ 1/s.W^50 := by
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (pow_pos s.Wp _),one_mul,
    ← log_le_log_iff (mul_pos (by norm_num) (pow_pos s.Wp _)) (exp_pos _),
    log_mul (by norm_num) (pow_pos s.Wp _).ne',log_exp,log_pow,Nat.cast_ofNat,s.logW,height]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),s.ℓ1]

theorem growth (st : x.Stalled cut s.count) {u : ℝ} (up : 0 ≤ u) (hu : u ≤ s.W^300*1) :
    x.fLog u ≤ x.fLog 1+x.base/1000 := by
  have l : (s.R:ℝ)^(0.001:ℝ) ≤ s.R :=
    (rpow_le_rpow_of_exponent_le s.R1 (by norm_num : (0.001:ℝ) ≤ 1)).trans_eq (rpow_one _)
  have room := hu.trans ((fit s).trans (l.trans (le_self_pow₀ s.R1 (by decide : 1200 ≠ 0))))
  exact ((volume_mono x.balls up room).trans st.high).trans_eq
    (show 1.001*x.base = x.base+x.base/1000 by ring)

end Smooth
end BabaiDiameter.LogLog.Bridge.Segment
