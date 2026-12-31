import BabaiDiameter.LogLog.SegmentPayCost

/-! The power charge for the retained centralizer in the small-intersection case. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Matrix Real Screen
open scoped Classical

set_option maxRecDepth 4096 in
theorem small_pay {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}
    (w : World s) (r : Rates s) (st : x.Stalled cut s.count) (big : s.bStar ≤ x.base)
    (tiny : Thin x.balls ((s.R:ℝ)^(0.04:ℝ)) (x.base/(s.q*s.ℓ)))
    {u : ℝ} (one : 1 ≤ u) (room : s.W^300*u ≤ (s.R:ℝ)^(0.001:ℝ))
    (top : x.fLog (s.W^300*u) ≤ x.fLog u+x.base/1000)
    (z : x.f.Q) (hz : z ∈ x.balls.sets (2*u)) {k : ℕ} (ord : k ≤ orderOf z)
    (high : (k:ℝ) ≤ s.W) (low : s.ℓ ≤ k)
    (mass : x.base/(10^260*r.A*k) ≤ center x.balls (s.W^9*u) z) :
    r.Paid w x z (center x.balls (s.W^9*u) z/2) := by
  have up := zero_le_one.trans one
  have e : x.base ≤ x.fLog u := volume_mono x.balls zero_le_one one
  have np := mul_nonneg (pow_nonneg s.Wp.le 9) up
  have cover : u ≤ s.W^9*u := le_mul_of_one_le_left up (one_le_pow₀ s.W1)
  have two : 2 ≤ s.W^9 := (Label.two s).trans (pow_le_pow_right₀ s.W1 (by decide))
  refine r.power_step w x.balls np (Pay.fit r one high low) (Pay.short st room)
    (volume_mono x.balls up cover) (top.trans (by linarith only [e])) ?_
    ((Pay.ample r high low).trans ((Label.entropy w big).trans e))
    (Pay.size r high low) (x.balls.mono (mul_le_mul_of_nonneg_right two up) hz) ord
    (Pay.cost r st low mass)
  exact tiny.mono (mul_nonneg (pow_nonneg s.Wp.le _) up) (Label.within s one room le_rfl)
    (Pay.thin r (Active.baseP st) e high low)

end BabaiDiameter.LogLog.Bridge
