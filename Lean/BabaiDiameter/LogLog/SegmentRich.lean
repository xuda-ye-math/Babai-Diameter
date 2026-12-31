import BabaiDiameter.LogLog.SegmentRichPhase
import BabaiDiameter.LogLog.SegmentRichBudget
import BabaiDiameter.LogLog.SegmentRichPass
import BabaiDiameter.LogLog.BridgeAverageResult

/-! A bounded-density state whose coefficients on the short ball are
uniformly separated from the unit circle. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge.Segment
open Matrix Real Finset
open scoped Classical ComplexOrder MatrixOrder commutatorElement

variable {s : Scales} {x : Stage s}

open Squares in
set_option maxRecDepth 4096 in
theorem strong_state (a : Segment x) (w : World s)
    (thin : Screen.Thin x.balls ((s.R:ℝ)^(0.08:ℝ)) (x.base/10)) :
    ∃ ρ : Matrix a.I a.I ℂ, Quantum.State ρ ∧ ν x*ρ.opNorm ≤ 1 ∧
      ∀ z ∈ x.balls.sets ((s.R:ℝ)^(0.05:ℝ)), z ≠ 1 →
        ‖(ρ*a.M z).trace‖ ≤ 1-1/64 := by
  let r := (s.R:ℝ)^(0.05:ℝ)
  have rp : 1 ≤ r := one_le_rpow s.R1 (by norm_num)
  have rs : r ≤ (s.R:ℝ) := by
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_le s.R1 (by norm_num : (0.05:ℝ) ≤ 1)
  have unit (g : x.f.Q) (hg : g ∈ x.balls.sets r) := a.localModel.unitary g (x.balls.mono rs hg)
  let T := {u : x.f.Q × ℂ // u.1 ∈ x.balls.sets r ∧ u.1 ≠ 1 ∧ ‖u.2‖ = 1}
  let B (i : T) := quad (delta (a.M i.val.1) i.val.2)
  have hi (i : T) : B i ≤ (4:ℝ) • (1 : Matrix a.I a.I ℂ) :=
    Rich.cap (unit _ i.property.1) i.property.2.2
  rcases alternative B (fun i => quad_nonneg _) hi
    (by norm_num : (0:ℝ) < 1/32) a.vp a.enough with ⟨ρ,st,b,test⟩ | ⟨μ,Z,ps,cost,small⟩
  · exact ⟨ρ,st,b,fun g hg ng => Rich.gap st (unit _ hg)
      (fun ξ hξ => test ⟨(g,ξ),hg,ng,hξ⟩)⟩
  obtain ⟨n,h,decay⟩ := Rich.height w
  obtain ⟨fit,len⟩ := Rich.length w h
  let σ := unifOn (x.balls.sets 1) ⟨1,x.balls.one zero_le_one⟩
  have short : σ.support ⊆ x.balls.sets r := by
    rw [show σ.support = x.balls.sets 1 from support_unifOn _ _]
    exact x.balls.mono rp
  have pass : ∀ g ∈ x.balls.sets ((8:ℝ)^n*r), g ≠ 1 → ∀ y ∈ x.balls.sets ((8:ℝ)^n*r), y ≠ 1 →
      9/10 ≤ σ.pr (fun l => ⁅l*g*l⁻¹,y⁆ ≠ 1) :=
    Rich.conjugators x.balls (mul_nonneg (by positivity) (zero_le_one.trans rp))
      fit (Rich.base a) thin
  rw [show (2:ℝ)*(1/32) = 1/16 by norm_num] at small
  obtain ⟨y,hy,ny,ξ,hξ,u⟩ := squares x.balls a.U a.uni a.W a.iso (zero_le_one.trans rp)
    (by positivity : 0 ≤ 10*√x.base/(s.R:ℝ)^250) a.M unit
    (fun g hg => a.near g (x.balls.mono rs hg)) σ short n pass μ
    (fun i => i.val.1) (fun i => i.val.2) (fun i => i.property) Z ps small
  have zn : 0 ≤ Z.trace.re := (nonneg_iff_posSemidef.mp ps).re_trace_nonneg
  exact ((a.sep y (x.balls.mono len hy) ny ξ hξ).not_ge
    (u.trans (Rich.budget a w h decay zn cost))).elim

end BabaiDiameter.LogLog.Bridge.Segment
