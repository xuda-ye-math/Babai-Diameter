import BabaiDiameter.LogLog.Segment
import BabaiDiameter.LogLog.OrderSingle

/-! The screen on the amplified quotient fits the common interval. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Real Screen
open scoped Classical

namespace Label

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}

def height (s : Scales) := 10^250*s.W

theorem high (w : World s) : 10^250 ≤ s.W := (w.big (by decide)).trans (s.q_le.trans s.ℓ_le)

theorem large (w : World s) : 10^30 ≤ s.W := (w.big (by decide)).trans (s.q_le.trans s.ℓ_le)

theorem entropy (w : World s) {b : ℝ} (big : s.bStar ≤ b) : s.W^80 ≤ b := by
  obtain ⟨bp,lo⟩ := Depth.Initial.base w.large big
  rw [← log_le_log_iff (pow_pos s.Wp _) bp,log_pow,s.logW,Nat.cast_ofNat]
  linarith only [lo,s.ℓp]

theorem lower (s : Scales) : s.W ≤ height s :=
  le_mul_of_one_le_left s.Wp.le (one_le_pow₀ (by norm_num))

theorem upper (w : World s) : height s ≤ s.W^2 := by
  rw [sq]
  exact mul_le_mul_of_nonneg_right (high w) s.Wp.le

theorem outer (w : World s) : height s^6 ≤ s.W^22 := by
  apply (pow_le_pow_left₀ (s.Wp.le.trans (lower s)) (upper w) _).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ s.W1 (by decide)

theorem window (w : World s) : 2*height s^3 ≤ s.W^9 := by
  apply (mul_le_mul (by linarith only [s.W_large] : 2 ≤ s.W)
    (pow_le_pow_left₀ (s.Wp.le.trans (lower s)) (upper w) 3)
    (pow_nonneg (s.Wp.le.trans (lower s)) _) s.Wp.le).trans
  rw [← pow_mul,← pow_succ']
  exact pow_le_pow_right₀ s.W1 (by decide)

theorem settings (r : Rates s) : r.d.K ≤ r.A := by
  linarith only [r.ka,r.d.large]

theorem short (r : Rates s) : r.d.K ≤ s.W := (settings r).trans
  (r.Aq.trans (s.q_le.trans s.ℓ_le))

theorem setup (w : World s) (r : Rates s) : r.d.K*height s^2 ≤ s.W^80 := by
  apply (mul_le_mul (short r) (pow_le_pow_left₀ (s.Wp.le.trans (lower s)) (upper w) 2)
    (sq_nonneg _) s.Wp.le).trans
  rw [← pow_mul,← pow_succ']
  exact pow_le_pow_right₀ s.W1 (by decide)

theorem precision (w : World s) : 1/(s.P:ℝ)^10000 ≤ exp (-(50*height s)) := by
  have h : height s ≤ log s.P := by
    have l := (w.big (by decide : 250 ≤ 600)).trans (le_self_pow₀ s.q1 (by decide : (6:ℕ) ≠ 0))
    exact (mul_le_mul_of_nonneg_right l s.Wp.le).trans
      ((le_mul_of_one_le_right (mul_nonneg (pow_nonneg s.qp.le _) s.Wp.le) s.ℓ1).trans s.Plo)
  rw [exp_neg,← one_div]
  apply one_div_le_one_div_of_le (exp_pos _)
  rw [← log_le_log_iff (exp_pos _) (pow_pos s.Pp _),log_exp,log_pow,Nat.cast_ofNat]
  linarith only [h,log_nonneg s.P1]

theorem dim {f : BabaiDiameter.LogLog.Frame s} (a : StrongModel f) : (Fintype.card a.I:ℝ) ≤ exp (height s) :=
  (by linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card a.I)] :
    (Fintype.card a.I:ℝ) ≤ 2*(Fintype.card a.I:ℝ)).trans
      ((log_le_iff_le_exp (by positivity)).mp a.dim)

end Label
end BabaiDiameter.LogLog.Bridge
