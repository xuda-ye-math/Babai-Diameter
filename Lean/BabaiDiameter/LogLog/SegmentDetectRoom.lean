import BabaiDiameter.LogLog.SegmentDetectError

/-! Rescale at the detector input radius. The exposed ball has the
same radius as the one on which the output coefficients are needed. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge.Segment
open Matrix Real Screen
open scoped Classical ComplexOrder MatrixOrder

namespace Detect

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P} {t h : ℝ}

abbrev width (s : Scales) := (s.R:ℝ)^(0.05:ℝ)

theorem width_le (s : Scales) : width s ≤ s.R :=
  rpow_le_self_of_one_le s.R1 (by norm_num)

theorem width_pos (s : Scales) : 0 < width s := rpow_pos_of_pos s.Rp _

theorem scaled {G : Type} [Group G] (V : BallSystem G) (tp : 0 < t) (u : ℝ) :
    (V.dilate tp.le).sets (u/t) = V.sets u :=
  congrArg V.sets (div_mul_cancel₀ _ tp.ne')

theorem four (w : World s) :
    4*width s ≤ (s.R:ℝ)^(0.08:ℝ) := by
  have big : 4 ≤ (s.R:ℝ)^(0.03:ℝ) := by
    rw [← log_le_log_iff (by norm_num) (rpow_pos_of_pos s.Rp _),log_rpow s.Rp]
    change log 4 ≤ 0.03*s.J
    linarith only [Rich.log_size w,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  rw [show (0.08:ℝ) = 0.03+0.05 by norm_num,rpow_add s.Rp]
  exact mul_le_mul_of_nonneg_right big (width_pos s).le

theorem room_bound (w : World s) (tp : 0 < t) (sub : t ≤ width s) :
    2*(width s/t)+width s/t+1 ≤ (s.R:ℝ)/t := by
  rw [le_div_iff₀ tp,add_mul,add_mul,mul_assoc,div_mul_cancel₀ _ tp.ne',one_mul]
  refine le_trans ?_ ((four w).trans (rpow_le_self_of_one_le s.R1 (by norm_num)))
  linarith only [sub]

theorem exposed (a : Segment x) (w : World s) (st : x.Stalled cut s.count)
    (thin : Thin x.balls ((s.R:ℝ)^(0.08:ℝ)) (x.base/10))
    (one : 1 ≤ t) (sub : t ≤ width s) :
    let V := x.balls.dilate (zero_le_one.trans one)
    let u := width s/t
    ∀ z ∈ V.sets u, z ≠ 1 →
      log ((V.sets (2*u+u+1)).card:ℝ)-log ((V.sets u).card:ℝ)+center V (2*u) z ≤ x.fLog t/4 := by
  intro V u z hz nz
  have tp := zero_lt_one.trans_le one
  have wp := width_pos s
  have up : 0 < u := div_pos wp tp
  have eq : V.sets u = x.balls.sets (width s) := scaled x.balls tp _
  rw [eq] at hz ⊢
  have lo : x.base ≤ x.fLog t := volume_mono x.balls zero_le_one one
  have mid : x.base ≤ log ((x.balls.sets (width s)).card:ℝ) :=
    volume_mono x.balls zero_le_one (one.trans sub)
  have cap : log ((V.sets (2*u+u+1)).card:ℝ) ≤ 1.001*x.base := by
    have h := volume_mono V (by positivity : 0 ≤ 2*u+u+1) (room_bound w tp sub)
    rw [show V.sets ((s.R:ℝ)/t) = x.balls.sets s.R from scaled x.balls tp _] at h
    exact h.trans ((volume_mono x.balls s.Rp.le
      (le_self_pow₀ s.R1 (by decide : (1200:ℕ) ≠ 0))).trans st.high)
  have cen : center V (2*u) z ≤ x.base/10 := by
    have y := thin z (x.balls.mono
      (rpow_le_rpow_of_exponent_le s.R1 (by norm_num : (0.05:ℝ) ≤ 0.08)) hz) nz
    change center x.balls (2*u*t) z ≤ _
    have d : 2*u*t ≤ (s.R:ℝ)^(0.08:ℝ) := by
      rw [mul_assoc,show u*t = width s from div_mul_cancel₀ _ tp.ne']
      exact (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) wp.le).trans (four w)
    exact (center_mono x.balls (by positivity) d z).trans y
  linarith only [cap,mid,cen,lo,a.bp]

end Detect
end BabaiDiameter.LogLog.Bridge.Segment
