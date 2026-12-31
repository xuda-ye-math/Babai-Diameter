import BabaiDiameter.LogLog.LowChoice

/-! Passing from the scale of the chart to the scale in the order test. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

namespace Low
variable {x : Stage s} {t : ℝ}
variable {w : World s} {r : Rates s} {M : ℝ}
open Screen Powers
variable {a b c g : ℝ} {k : ℕ}

namespace Success
variable (z : Success x) (p : Ticket r x.b g (weight x) k)

include p

theorem many (h : Low x) (w : World s) : (k:ℝ)^80 ≤ x.b :=
  (pow_le_pow_left₀ p.pos.le p.kv 80).trans (h.wpower _ (by decide) w)

set_option maxRecDepth 8192 in
theorem precise (h : Low x) (u : Span s s.J) :
    1/(Y s.J)^900 ≤ 1/(k:ℝ)^1000 := by
  apply one_div_le_one_div_of_le (pow_pos p.pos _)
  have kp : 0 < Y s.J := (lp _).trans_le u.LY
  rw [← log_le_log_iff (pow_pos p.pos _) (pow_pos kp _),log_pow,log_pow]
  push_cast
  have high := p.wk.trans (p.kv.trans (h.weight_bound u))
  unfold Ticket.width at high
  linarith only [high,p.lp]

set_option maxRecDepth 8192 in
theorem trace_error : 1/(k:ℝ)^1000 + 2*exp (-(Ticket.width k)) ≤ 1/(k:ℝ)^50 := by
  have eq : exp (Ticket.width k) = (k:ℝ)^1000 := by
    rw [show Ticket.width k = log ((k:ℝ)^1000) by rw [log_pow,Ticket.width]; norm_num,
      exp_log (pow_pos p.pos _)]
  rw [Real.exp_neg,eq,inv_eq_one_div,show 1/(k:ℝ)^1000 + 2*(1/(k:ℝ)^1000) = 3/(k:ℝ)^1000 by ring,
    div_le_div_iff₀ (pow_pos p.pos _) (pow_pos p.pos _),one_mul]
  apply (mul_le_mul_of_nonneg_right (by linarith only [p.big] : 3 ≤ (k:ℝ))
    (pow_nonneg p.pos.le _)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ p.one (by decide)

theorem dim_cost (h : Low x) :
    10^8*z.l.dim*log (2*k) ≤ x.b := by
  have logle := (log_le_self (mul_pos (by norm_num : (0:ℝ) < 2) p.pos).le).trans
    (mul_le_mul_of_nonneg_left p.kv (by norm_num))
  have le := mul_le_mul_of_nonneg_right r.one (mul_pos h.wpos z.l.dp).le
  linarith only [mul_le_mul_of_nonneg_left logle z.l.dp.le,z.l.control h r,le,h.bp]

theorem log_cost : log (2*r.d.C) ≤ (k:ℝ)^2 :=
  (log_le_self (mul_pos (by norm_num : (0:ℝ) < 2) r.Cp).le).trans
    ((r.twoC.trans p.budget).trans (le_self_pow₀ p.one (by decide)))

end Success
end Low
end BabaiDiameter.LogLog
