import BabaiDiameter.LogLog.SegmentDetectChoice

/-! The exact action has a low-density state on the compressed space
with small coefficients throughout the test ball. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge.Segment
open Matrix Real Screen
open scoped Classical ComplexOrder MatrixOrder

set_option maxRecDepth 4096 in
theorem detect {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}
    (a : Segment x) (w : World s) (r : Rates s) (st : x.Stalled cut s.count)
    (thin : Thin x.balls ((s.R:ℝ)^(0.08:ℝ)) (x.base/10))
    {t h : ℝ} (one : 1 ≤ t) (low : r.d.K ≤ h) (high : 100*h ≤ s.J)
    (size : r.d.K*h^2 ≤ x.base) (room : h^6*t ≤ (s.R:ℝ)^(0.05:ℝ))
    (top : x.fLog (h^6*t) ≤ x.fLog t+x.base/1000)
    (cen : Thin x.balls (h^6*t) (x.base/(r.d.K*h))) :
    let P := a.W*a.Wᴴ
    ∃ σ : Matrix a.J a.J ℂ, Quantum.State σ ∧ P*σ=σ ∧ x.base*σ.opNorm ≤ (s.R:ℝ)^201 ∧
      (∀ z ∈ x.balls.sets s.R,
        ((1-P)*a.U z*CFC.sqrt σ).frobeniusNorm ≤ 1/(s.R:ℝ)^148) ∧
      ∀ z ∈ x.balls.sets ((s.R:ℝ)^(0.05:ℝ)), z ≠ 1 →
        ‖(σ*a.U z).trace‖ ≤ 3*exp (-h) := by
  intro P
  obtain ⟨ω,so,cost,small⟩ := Detect.filtered a w r st thin one low high size room top cen
  obtain ⟨_,_,state,supp,op,bound⟩ :=
    Bridge.embed a.U a.W a.iso a.M ω so (Detect.error a w so cost)
  refine ⟨a.W*ω*a.Wᴴ,state,supp,(mul_le_mul_of_nonneg_left op a.bp.le).trans cost,
    fun z hz => (bound z hz).1,?_⟩
  intro z hz nz
  have e := (bound z (x.balls.mono (Detect.width_le s) hz)).2.1
  have c : ‖(ω*a.M z).trace‖ ≤ 2*exp (-h) := (le_maxCoeff hz nz).trans small
  apply (norm_le_norm_sub_add _ (ω*a.M z).trace).trans
  exact (add_le_add (e.trans (Detect.small high)) c).trans_eq (by ring)

end BabaiDiameter.LogLog.Bridge.Segment
