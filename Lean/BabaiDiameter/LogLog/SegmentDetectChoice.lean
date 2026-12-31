import BabaiDiameter.LogLog.SegmentDetectRoom

/-! Feed the common coefficient gap to the detector on the rescaled
balls and retain its density estimate. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge.Segment
open Matrix Real Screen
open scoped Classical ComplexOrder MatrixOrder

namespace Detect

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P} {t h : ℝ}

set_option maxRecDepth 4096 in
theorem filtered (a : Segment x) (w : World s) (r : Rates s) (st : x.Stalled cut s.count)
    (thin : Thin x.balls ((s.R:ℝ)^(0.08:ℝ)) (x.base/10))
    (one : 1 ≤ t) (low : r.d.K ≤ h) (high : 100*h ≤ s.J)
    (size : r.d.K*h^2 ≤ x.base) (room : h^6*t ≤ width s)
    (top : x.fLog (h^6*t) ≤ x.fLog t+x.base/1000)
    (cen : Thin x.balls (h^6*t) (x.base/(r.d.K*h))) :
    ∃ ω : Matrix a.I a.I ℂ, Quantum.State ω ∧ x.base*ω.opNorm ≤ (s.R:ℝ)^201 ∧
      maxCoeff a.M (x.balls.sets (width s)) ω ≤ 2*exp (-h) := by
  have tp := zero_lt_one.trans_le one
  have hp : 1000 ≤ h := r.d.large.trans low
  have h6 : 2 ≤ h^6 := (by linarith only [hp] : 2 ≤ h).trans
    (le_self_pow₀ (by linarith only [hp]) (by decide))
  let V := x.balls.dilate tp.le
  let S := (s.R:ℝ)/t
  let u := width s/t
  have big : x.base ≤ x.fLog t := volume_mono x.balls zero_le_one one
  have eq : log ((V.sets 1).card:ℝ) = x.fLog t := by
    change x.fLog (1*t) = x.fLog t
    rw [one_mul]
  have upper : log ((V.sets (h^6)).card:ℝ) ≤ x.fLog t+x.fLog t/1000 :=
    top.trans (add_le_add le_rfl (div_le_div_of_nonneg_right big (by norm_num)))
  obtain ⟨q⟩ := r.d.choose (V:=V) low (size.trans big) eq le_rfl upper
  have small : Thin V (h^6) (x.fLog t/(r.d.K*h)) := by
    intro z hz nz
    have kp : 0 ≤ r.d.K := by linarith only [r.d.large]
    exact (cen z hz nz).trans (div_le_div_of_nonneg_right big
      (mul_nonneg kp (by linarith only [hp])))
  have m : Model (V.sets S) (exp (-(50*h))) ((1/ν x)*r.d.factorBound) a.M := by
    rw [show V.sets S = x.balls.sets s.R from scaled x.balls tp _]
    exact model a w r high
  obtain ⟨ρ,state,op,coeff⟩ := a.strong_state w thin
  have cost : ρ.opNorm ≤ 1/ν x := (le_div_iff₀ a.vp).mpr ((mul_comm _ _).trans_le op)
  have gap : maxCoeff a.M (V.sets 2) ρ ≤ 1-1/10^244 := by
    have scale : (1:ℝ)/10^244 ≤ 1/64 := one_div_le_one_div_of_le (by norm_num)
      ((by norm_num : (64:ℝ) ≤ 10^2).trans (pow_le_pow_right₀ (by norm_num) (by decide)))
    have le := (mul_le_mul_of_nonneg_right h6 tp.le).trans room
    exact maxCoeff_le (by linarith only [scale]) fun z hz nz =>
      (coeff z (x.balls.mono le hz) nz).trans (by linarith only [scale])
  have sub : t ≤ width s := (le_mul_of_one_le_left tp.le (one_le_two.trans h6)).trans room
  have rs : h^6 ≤ S := (le_div_iff₀ tp).mpr (room.trans (width_le _))
  have un : 0 ≤ u := div_nonneg (width_pos s).le tp.le
  obtain ⟨ω,so,bound,meas⟩ := q.detect m rs (ρ:=ρ) state cost gap small un un
    (room_bound w tp sub) (exposed a w st thin one sub)
  rw [show V.sets u = x.balls.sets (width s) from scaled x.balls tp _] at meas
  refine ⟨ω,so,?_,meas⟩
  exact (mul_le_mul_of_nonneg_left (bound.trans
    (mul_le_mul_of_nonneg_left r.d.le_factor (one_div_pos.mpr a.vp).le)) a.bp.le).trans
      (density a r)

end Detect
end BabaiDiameter.LogLog.Bridge.Segment
