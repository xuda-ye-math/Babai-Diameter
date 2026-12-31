import BabaiDiameter.LogLog.LowFlat

/-! Payment by distinct powers when the logarithmic loss exceeds the fixed allowance. -/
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

variable {cut : Cutoff s.a.A s.P}

theorem payment (h : Low x) (w : World s) (r : Rates s) (z : Success x)
    (ready : x.Ready cut) (one : 1 ≤ c) (room : weight x^310*c ≤ b) (fit : b ≤ L s.J)
    (short : b ≤ s.R)
    (top : x.growth b ≤ x.growth c+x.b/√(weight x))
    (thin : Thin (wordBalls x.A) b (2*max g (x.b/weight x^2)))
    (y : x.f.Q) (hy : y ∈ ball x.A c) (ny : y ≠ 1)
    (bound : x.b/(r.A*weight x) ≤ g) : r.Paid w x y (g/2) := by
  by_cases cost : fee x.b (g/2) ≤ r.A
  · exact r.plain_step w cost
  have gp := (div_pos h.bp (mul_pos r.pos h.wpos)).trans_le bound
  have lower : x.b/weight x^2 ≤ g := by
    refine le_trans ?_ bound
    rw [sq]
    exact div_le_div_of_nonneg_left h.bp.le (mul_pos r.pos h.wpos)
      (mul_le_mul_of_nonneg_right (r.Aq.trans h.qweight) h.wpos.le)
  obtain ⟨k,p⟩ := buy r h.bp gp h.one_weight h.below lower (lt_of_not_ge cost)
  have cp := zero_lt_one.trans_le one
  have bp := (mul_pos (pow_pos h.wpos _) cp).trans_le room
  have small := thin.mono bp.le le_rfl p.floors
  have far := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.pos.le p.kv _) cp.le).trans room

  have val := Success.supply p h w z one far fit top small
  have sub := ((ball_mono (S:=x.A) short).trans (x.words s.Rp.le)).trans (x.short cut ready s.RU)
  have len := s.short_le_six.trans (pow_le_pow_right₀ s.P1 (by decide : 6 ≤ 100))
  exact p.pay w (wordBalls x.A) cp
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p.one (by decide)) cp.le).trans far)
    (sub.trans (x.f.V.mono len)) le_rfl (Success.many p h w) (basic x one)
    (top.trans (add_le_add le_rfl p.spread)) small val y hy ny

end Low
end BabaiDiameter.LogLog
