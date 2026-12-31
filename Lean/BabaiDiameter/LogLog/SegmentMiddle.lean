import BabaiDiameter.LogLog.SegmentDetect
import BabaiDiameter.LogLog.SegmentRepeat

/-! A power ticket and a volume plateau give the repeated order test. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge.Segment
open Matrix Real Screen
open scoped ComplexOrder MatrixOrder Classical commutatorElement

namespace Middle

variable {s : Scales} {x : Stage s} {r : Rates s} {g u : ℝ} {k : ℕ}
    (p : Powers.Ticket r x.base g (s.q*s.ℓ) k)
include p

theorem many (a : Segment x) (w : World s) : (k:ℝ)^80 ≤ x.base := by
  refine ((pow_le_pow_right₀ p.one (show 80 ≤ 10000 by decide)).trans p.room).trans ?_
  have d : 1 ≤ (Fintype.card a.I:ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  exact (le_mul_of_one_le_left (mul_nonneg s.qp.le s.ℓp.le)
    (one_le_mul_of_one_le_of_one_le (by norm_num) d)).trans (Loss.reserve a w)

theorem high : 100*Powers.Ticket.width k ≤ s.J := by
  have h : 100*Powers.Ticket.width k ≤ (k:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith only [p.big]) p.wk p.wpos.le p.pos.le
  refine (h.trans ((pow_le_pow_right₀ p.one (by decide)).trans p.room)).trans ?_
  exact (mul_le_mul_of_nonneg_right (le_self_pow₀ s.q1 (by decide)) s.ℓp.le).trans s.Jlo

theorem short (up : 0 < u) : Powers.Ticket.width k^6*u ≤ (s.q*s.ℓ)^100*u :=
  mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ p.wpos.le (p.wk.trans p.kv) 6).trans
    (pow_le_pow_right₀ (p.one.trans p.kv) (by decide))) up.le

theorem small : 3*exp (-Powers.Ticket.width k) ≤ 1/(k:ℝ)^50 := by
  have e : (k:ℝ)^51 ≤ exp (Powers.Ticket.width k) := by
    rw [← log_le_iff_le_exp (pow_pos p.pos 51),log_pow,Nat.cast_ofNat,Powers.Ticket.width]
    linarith only [p.lp]
  rw [exp_neg,←div_eq_mul_inv]
  refine (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3) (pow_pos p.pos _) e).trans ?_
  rw [pow_succ,←div_div,div_right_comm]
  exact div_le_div_of_nonneg_right
    ((div_le_one p.pos).mpr (by linarith only [p.big])) (pow_nonneg p.pos.le _)

end Middle

theorem middle {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}
    (a : Segment x) (w : World s) (r : Rates s) (st : x.Stalled cut s.count)
    (thin : Thin x.balls ((s.R:ℝ)^(0.08:ℝ)) (x.base/10))
    {g u : ℝ} {k : ℕ} (p : Powers.Ticket r x.base g (s.q*s.ℓ) k)
    (one : 1 ≤ u) (room : (s.q*s.ℓ)^100*u ≤ (s.R:ℝ)^(0.041:ℝ))
    (top : x.fLog ((s.q*s.ℓ)^100*u) ≤ x.fLog u+x.base/√(s.q*s.ℓ))
    (cen : Thin x.balls ((s.q*s.ℓ)^100*u) (√(x.base*g))) :
    (k:ℝ)^80 ≤ x.base ∧
    Orders.Available (x.balls.dilate (by linarith only [one] : 0 ≤ 4*u)) k x.base := by
  have up := zero_lt_one.trans_le one
  have fit := Middle.short p up
  have nonneg := mul_nonneg (pow_nonneg p.wpos.le 6) up.le
  have many := Middle.many p a w
  obtain ⟨σ,state,supp,cost,leak,coef⟩ :=
    a.detect w r st thin one p.kwide (Middle.high p) (p.large many)
      ((fit.trans room).trans (rpow_le_rpow_of_exponent_le s.R1 (by norm_num)))
      ((volume_mono x.balls nonneg fit).trans
        (top.trans (add_le_add le_rfl (p.spread.trans (p.top le_rfl)))))
      (cen.mono nonneg fit (p.plateau.trans (p.thin le_rfl p.wpos p.wk)))
  exact ⟨many,a.repeat_order w p up room σ state supp cost leak
    (fun z hz nz => (coef z hz nz).trans (Middle.small p))⟩

end BabaiDiameter.LogLog.Bridge.Segment
