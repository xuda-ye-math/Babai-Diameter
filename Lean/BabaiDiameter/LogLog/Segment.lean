import BabaiDiameter.LogLog.BridgeClose
import BabaiDiameter.LogLog.SegmentEmbed

/-! A separating compression, with its exact unitary action and dimension estimates. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

namespace Bridge
variable {x : Stage s} {cut : Cutoff s.a.A s.P}
open scoped ComplexOrder MatrixOrder

set_option maxRecDepth 8192
structure Segment (x : Stage s) where
  big : s.bStar ≤ x.base
  I : Type
  J : Type
  [fi : Fintype I]
  [di : DecidableEq I]
  [ne : Nonempty I]
  [fj : Fintype J]
  [dj : DecidableEq J]
  U : x.f.Q →* Matrix J J ℂ
  W : Matrix J I ℂ
  M : x.f.Q → Matrix I I ℂ
  uni : ∀ g, U g ∈ unitaryGroup J ℂ
  iso : Wᴴ*W=1
  localModel : LocalModel (x.balls.sets s.R) 3 M
  rank : (Fintype.card I:ℝ)*s.J ≤ exp 600*x.base
  lower : x.base/(s.R:ℝ)^181 ≤ Fintype.card I
  near : ∀ g ∈ x.balls.sets (s.R:ℝ), (U g*W-W*M g).frobeniusNorm ≤ 10*√x.base/(s.R:ℝ)^250
  sep : ∀ g ∈ x.balls.sets ((s.R:ℝ)^(1/8:ℝ)), g ≠ 1 → ∀ ζ : ℂ, ‖ζ‖=1 →
    √x.base/(s.R:ℝ)^90 < (U g*W-ζ • W).frobeniusNorm

attribute [instance] Segment.fi Segment.di Segment.ne Segment.fj Segment.dj

namespace Segment

abbrev ν (x : Stage s) := x.base/(s.R:ℝ)^200

theorem bp (a : Segment x) : 0 < x.base :=
  (mul_pos (log_pos (by norm_num : (1:ℝ) < 2)) (rpow_pos_of_pos s.Wp _)).trans_le a.big

theorem vp (a : Segment x) : 0 < ν x := div_pos a.bp (pow_pos s.Rp _)

theorem enough (a : Segment x) : ν x ≤ Fintype.card a.I :=
  (div_le_div_of_nonneg_left a.bp.le (pow_pos s.Rp _)
    (pow_le_pow_right₀ s.R1 (by decide : 181 ≤ 200))).trans a.lower

end Segment
end Bridge
end BabaiDiameter.LogLog
