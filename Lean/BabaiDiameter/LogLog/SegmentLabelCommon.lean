import BabaiDiameter.LogLog.SegmentLabelThreshold

/-! The centralizer and probability bounds on the same interval. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Real Screen
open scoped Classical

namespace Label

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}

variable {u : ℝ}

theorem two (s : Scales) : 2 ≤ s.W^2 :=
  (by linarith only [s.W_large] : (2:ℝ) ≤ s.W).trans (le_self_pow₀ s.W1 (by decide))

theorem upper_center (thin : Thin x.balls ((s.R:ℝ)^(0.04:ℝ)) (x.base/(s.q*s.ℓ)))
    (one : 1 ≤ u) (room : s.W^300*u ≤ (s.R:ℝ)^(0.001:ℝ))
    (z : x.f.Q) (hz : z ∈ x.balls.sets (2*u)) (ne : z ≠ 1) :
    center x.balls (s.W^9*u) z ≤ x.base/(s.q*s.ℓ) := by
  have np := zero_le_one.trans one
  have up : 2 ≤ s.W^9 := (two s).trans (pow_le_pow_right₀ s.W1 (by decide))
  have sub := x.balls.mono (mul_le_mul_of_nonneg_right up np)
  exact thin.mono (mul_nonneg (pow_nonneg s.Wp.le _) np)
    (within s one room (pow_le_pow_right₀ s.W1 (by decide : 9 ≤ 300))) le_rfl z (sub hz) ne

theorem probability (w : World s) (st : x.Stalled cut s.count)
    (big : s.bStar ≤ x.base)
    (thin : Thin x.balls ((s.R:ℝ)^(0.04:ℝ)) (x.base/(s.q*s.ℓ)))
    (one : 1 ≤ u) (room : s.W^300*u ≤ (s.R:ℝ)^(0.001:ℝ))
    (top : x.fLog (s.W^300*u) ≤ x.fLog u+x.base/1000)
    (yes : Orders.Available (x.balls.dilate (zero_le_one.trans one)) s.W (x.fLog u))
    {t : ℕ} (tl : 2 ≤ t) (tu : (t:ℝ) ≤ s.W) :
    orderMass (x.balls.dilate (zero_le_one.trans one)) t ≤ exp (-(x.fLog u/(10^12*t))) := by
  have b : x.base ≤ x.fLog u := volume_mono x.balls zero_le_one one
  have f := (Active.baseP st).trans_le b
  have lim : x.base/(s.q*s.ℓ) ≤ x.fLog u/3 := by
    exact div_le_div₀ f.le b (by norm_num)
      ((by linarith only [s.large] : 3 ≤ s.q).trans (le_mul_of_one_le_right s.qp.le s.ℓ1))
  have room' := within s one room (pow_le_pow_right₀ s.W1 (by decide : 2 ≤ 300))
  have cost := thin.mono (mul_nonneg (sq_nonneg _) (zero_le_one.trans one)) room' lim
  have h := growth one top (by norm_num : (0:ℝ) ≤ 2)
    ((two s).trans (pow_le_pow_right₀ s.W1 (by decide)))
  exact Orders.probability _ (base_volume x one).symm ((entropy w big).trans b) (large w)
    (h.trans (by linarith only [f])) cost yes tl tu

end Label
end BabaiDiameter.LogLog.Bridge
