import BabaiDiameter.LogLog.SegmentCentral
import BabaiDiameter.LogLog.SegmentPay
import BabaiDiameter.LogLog.SegmentFine
import BabaiDiameter.LogLog.SegmentSmooth

/-! The detected difference supplies both the table and its labels. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

namespace Bridge
variable {x : Stage s} {cut : Cutoff s.a.A s.P}
open scoped ComplexOrder MatrixOrder

open Screen
namespace Segment
variable (a : Segment x) (w : World s) (r : Rates s) (st : x.Stalled cut s.count)

set_option maxRecDepth 8192

theorem margin {k : ℕ} (high : (k:ℝ) ≤ s.W) (low : s.ℓ ≤ k) :
    2*(10^260*r.A*k) ≤ s.W^3 := by
  have b : 2*10^260 ≤ r.A := by
    apply le_trans _ (r.big (by decide : 261 ≤ 600))
    rw [pow_succ' (10:ℝ) 260]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have c : r.A^2 ≤ s.W := ((pow_le_pow_right₀ r.one (by decide : 2 ≤ 10)).trans
    r.huge).trans (s.q_le.trans s.ℓ_le)
  rw [←mul_assoc,←mul_assoc,pow_succ s.W 2]
  refine mul_le_mul ?_ high (s.ℓp.le.trans low) (sq_nonneg _)
  exact ((mul_le_mul_of_nonneg_right b r.pos.le).trans_eq (sq _).symm).trans
    (c.trans (le_self_pow₀ s.W1 (by decide : 2 ≠ 0)))

include a st

theorem small (thin : Thin x.balls ((s.R:ℝ)^(0.08:ℝ)) (x.base/10))
    (tiny : Thin x.balls ((s.R:ℝ)^(0.04:ℝ)) (x.base/(s.q*s.ℓ))) : r.Resolves w cut x := by
  obtain ⟨u,one,room,top,yes,σ,state,supp,cost,coef⟩ := a.smooth w r st thin tiny

  obtain ⟨z,hz,nz,k,ord,high,low,mass⟩ := label w r st a.big tiny one room top yes
  have kp := s.ℓp.trans_le low
  have p := mul_pos (mul_pos (pow_pos (by norm_num : (0:ℝ) < 10) 260) r.pos) kp
  have two : 2 ≤ s.W^9 := (Label.two s).trans (pow_le_pow_right₀ s.W1 (by decide))
  have up := zero_le_one.trans one
  have hi : s.W^9*u ≤ (s.R:ℝ)^(0.003:ℝ) :=
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ s.W1 (by decide)) up).trans room).trans
      (rpow_le_rpow_of_exponent_le s.R1 (by norm_num))
  have cut : x.base/s.W^3 ≤ center x.balls (s.W^9*u) z/2 := by
    refine (div_le_div_of_nonneg_left a.bp.le (mul_pos (by norm_num) p) (margin r high low)).trans ?_
    rw [mul_comm,←div_div]
    exact div_le_div_of_nonneg_right mass (by norm_num)
  exact advance w r st (mul_nonneg (pow_nonneg s.Wp.le _) up)
    (hi.trans (rpow_le_self_of_one_le s.R1 (by norm_num)))
    (x.balls.mono (mul_le_mul_of_nonneg_right two up) hz) nz
    ((div_pos a.bp p).trans_le mass) cut
    (fun S ne sub => a.fine_loss w st σ state supp cost coef S ne (sub.trans (x.balls.mono hi)))
    (small_pay w r st a.big tiny one room top z hz ord high low mass)

end Segment
end Bridge
end BabaiDiameter.LogLog
