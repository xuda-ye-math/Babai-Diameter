import BabaiDiameter.LogLog.SegmentLabel
import BabaiDiameter.LogLog.PowerRange

/-! The selected order affords the detector height and the power-test radii. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Real Matrix Screen
open scoped Classical

namespace Pay

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P} {u : ℝ} {k : ℕ}

theorem budget (r : Rates s) (low : s.ℓ ≤ k) : r.A ≤ log k :=
  r.Aq.trans ((le_self_pow₀ s.q1 (by decide : (4:ℕ) ≠ 0)).trans
    (s.slow_log.trans (log_le_log s.ℓp low)))

theorem size (r : Rates s) (high : (k:ℝ) ≤ s.W) (low : s.ℓ ≤ k) : Powers.Size r k := by
  refine ⟨?_,high.trans s.W_le_P,?_⟩
  · exact_mod_cast (show (2:ℝ) ≤ k by linarith only [low,s.ℓ_large])
  exact (div_le_self r.pos.le (by norm_num : (1:ℝ) ≤ 10^12)).trans (budget r low)

theorem upper (high : (k:ℝ) ≤ s.W) (low : s.ℓ ≤ k) : Powers.height k ≤ 10*s.ℓ :=
  mul_le_mul_of_nonneg_left ((log_le_log (s.ℓp.trans_le low) high).trans_eq s.logW) (by norm_num)

theorem height (high : (k:ℝ) ≤ s.W) (low : s.ℓ ≤ k) : Powers.height k ≤ s.W := by
  apply (upper high low).trans
  apply (mul_le_mul_of_nonneg_right (by linarith only [s.ℓ_large] : 10 ≤ s.ℓ) s.ℓp.le).trans
  rw [← sq]
  exact s.ℓpow (by decide)

theorem fit (r : Rates s) (one : 1 ≤ u) (high : (k:ℝ) ≤ s.W) (low : s.ℓ ≤ k) :
    (Powers.height k)^6*(10*k*(s.W^9*u)) ≤ s.W^300*u := by
  have hp : 0 ≤ Powers.height k := by linarith only [(size r high low).wp]
  have l : 10*(k:ℝ) ≤ s.W*s.W := mul_le_mul
    (by linarith only [s.W_large]) high (Nat.cast_nonneg _) s.Wp.le
  apply (mul_le_mul (pow_le_pow_left₀ hp (height high low) 6)
    (mul_le_mul_of_nonneg_right l (mul_nonneg (pow_nonneg s.Wp.le 9) (zero_le_one.trans one)))
    (by have := s.Wp; positivity) (pow_nonneg s.Wp.le _)).trans
  rw [show s.W^6*(s.W*s.W*(s.W^9*u)) = s.W^17*u by ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ s.W1 (by decide)) (zero_le_one.trans one)

theorem ample (r : Rates s) (high : (k:ℝ) ≤ s.W) (low : s.ℓ ≤ k) :
    r.d.K*(Powers.height k)^2 ≤ s.W^80 := by
  have hp : 0 ≤ Powers.height k := by linarith only [(size r high low).wp]
  apply (mul_le_mul (Label.short r) (pow_le_pow_left₀ hp (height high low) 2)
    (sq_nonneg _) s.Wp.le).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ s.W1 (by decide)

theorem thin (r : Rates s) {b H : ℝ} (bp : 0 < b) (bh : b ≤ H)
    (high : (k:ℝ) ≤ s.W) (low : s.ℓ ≤ k) :
    b/(s.q*s.ℓ) ≤ H/(r.d.K*Powers.height k) := by
  have hp : 0 < Powers.height k := by linarith only [(size r high low).wp]
  have kp : 0 < r.d.K := by linarith only [r.d.large]
  have scale : 10*r.d.K ≤ s.q := by
    linarith only [r.ka,r.Aq,kp]
  refine div_le_div₀ (bp.le.trans bh) bh (mul_pos kp hp) ?_
  apply (mul_le_mul_of_nonneg_left (upper high low) kp.le).trans
  rw [← mul_assoc,mul_comm r.d.K]
  exact mul_le_mul_of_nonneg_right scale s.ℓp.le

end Pay
end BabaiDiameter.LogLog.Bridge
