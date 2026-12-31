import BabaiDiameter.LogLog.SegmentLabelPick

/-! A large order pays for the screen directly. A smaller order pays
through the exponential estimate for the difference distribution. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Real Screen
open scoped Classical

namespace Label

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}

variable {b F c k : ℝ}

set_option maxRecDepth 4096 in
theorem long_pay (r : Rates s) (bp : 0 ≤ b) (le : b ≤ F)
    (cover : s.W ≤ 2*k) (low : F/(r.d.K*height s) ≤ c) :
    b/(10^260*r.A*k) ≤ c := by
  have hp := s.Wp.trans_le (lower s)
  have p : 0 < r.d.K := by linarith only [r.d.large]
  have kp : 0 ≤ k := by linarith only [cover,s.Wp]
  have h : height s ≤ 10^250*(2*k) :=
    mul_le_mul_of_nonneg_left cover (by positivity)
  refine (div_le_div₀ (bp.trans le) le (mul_pos p hp) ?_).trans low
  apply (mul_le_mul (settings r) h hp.le r.pos.le).trans
  rw [show r.A*(10^250*(2*k)) = (2*10^250)*(r.A*k) by ring,mul_assoc (10^260:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg r.pos.le kp)
  exact (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 10) (by positivity)).trans
    (by rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by decide))

theorem short_pay (r : Rates s) (bp : 0 ≤ b) (le : b ≤ F) (kp : 0 < k)
    (p : exp (-(3*c)) ≤ exp (-(F/(10^12*k)))) :
    b/(10^260*r.A*k) ≤ c := by
  have l := exp_le_exp.mp p
  have h : F/(3*10^12*k) ≤ c := by
    rw [mul_assoc,mul_comm (3:ℝ),← div_div]
    linarith only [l]
  refine (div_le_div₀ (bp.trans le) le (by positivity) ?_).trans h
  apply mul_le_mul_of_nonneg_right _ kp.le
  apply le_trans _ (le_mul_of_one_le_right (by positivity) r.one)
  exact (mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ) ≤ 10) (by positivity)).trans
    (by rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by decide))

set_option maxRecDepth 4096 in
theorem enough (r : Rates s) (bp : 0 < b) (kp : 0 < k)
    (low : b/(10^260*r.A*k) ≤ c) (high : c ≤ b/(s.q*s.ℓ)) : s.ℓ ≤ k := by
  have pos : 0 < 10^260*r.A := mul_pos (by positivity) r.pos
  have den := (div_le_div_iff₀ (mul_pos pos kp) (mul_pos s.qp s.ℓp)).mp (low.trans high)
  have room : 10^260*r.A ≤ s.q := by
    apply le_trans (mul_le_mul_of_nonneg_right (r.big (by decide)) r.pos.le)
    rw [← sq]
    exact (pow_le_pow_right₀ r.one (by decide)).trans r.huge
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right room s.ℓp.le).trans
    (le_of_mul_le_mul_left den bp)) pos

end Label
end BabaiDiameter.LogLog.Bridge
