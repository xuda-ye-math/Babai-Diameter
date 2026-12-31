import BabaiDiameter.LogLog.SegmentCentral
import BabaiDiameter.LogLog.SegmentGrid
import BabaiDiameter.LogLog.SegmentMiddle

/-! Retaining the same centralizer through the order estimate and the power charge. -/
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

include a st

theorem plateau (thin : Thin x.balls ((s.R:ℝ)^(0.08:ℝ)) (x.base/10))
    (many : ¬ Thin x.balls ((s.R:ℝ)^(0.04:ℝ)) (x.base/(s.q*s.ℓ))) :
    r.Resolves w cut x := by
  let v := s.q*s.ℓ
  obtain ⟨u,one,range,top,z,hz,nz,mass,cen⟩ := grid w st thin many
  have vp : 0 < v := mul_pos s.qp s.ℓp
  have v1 : 1 ≤ v := one_le_mul_of_one_le_of_one_le s.q1 s.ℓ1
  have up := zero_lt_one.trans_le one
  have small : u ≤ (s.R:ℝ)^(0.041:ℝ) :=
    (le_mul_of_one_le_left up.le (one_le_pow₀ v1)).trans range
  have big := rpow_le_self_of_one_le s.R1 (by norm_num : (0.041:ℝ) ≤ 1)
  have gp := (div_pos a.bp vp).trans_le mass
  refine advance w r st up.le (small.trans big) hz nz gp
    (show x.base/(2*v) ≤ _ by rw [mul_comm,←div_div]; exact div_le_div_of_nonneg_right mass (by norm_num))
    (fun S ne sub => a.strong_loss w st thin S ne (sub.trans (x.balls.mono small))) ?_

  by_cases price : fee x.base (center x.balls u z/2) ≤ r.A
  · exact r.plain_step w ((add_le_add le_rfl (max_le_max
      (sub_le_sub (log_le_log (s.Jp.trans_le st.big) x.base_lower) le_rfl) le_rfl)).trans price)
  have high : v ≤ s.P :=
    ((mul_le_mul_of_nonneg_right s.q_le s.ℓp.le).trans_eq (sq _).symm).trans
      ((s.ℓpow (by decide)).trans s.W_le_P)
  obtain ⟨k,p⟩ := Powers.buy r a.bp gp v1 high
    ((div_le_div_of_nonneg_left a.bp.le vp (le_self_pow₀ v1 (by decide))).trans mass)
    (lt_of_not_ge price)
  obtain ⟨huge,test⟩ := a.middle w r st thin p one range top cen
  have len := s.short_le_six.trans (pow_le_pow_right₀ s.P1 (by decide : 6 ≤ 100))
  have sub := ((x.balls.mono (range.trans big)).trans (x.short cut st.ready s.RU)).trans
    (x.f.V.mono len)
  have room : (k:ℝ)^10*u ≤ v^100*u :=
    mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ p.pos.le p.kv 10).trans
      (pow_le_pow_right₀ v1 (by decide))) up.le
  exact p.pay w x.balls up room sub x.base_lower huge
    (volume_mono x.balls zero_le_one one) (top.trans (add_le_add le_rfl p.spread))
    (cen.mono (mul_nonneg (pow_nonneg vp.le _) up.le) le_rfl p.plateau)
    test z hz nz

end Segment
end Bridge
end BabaiDiameter.LogLog
