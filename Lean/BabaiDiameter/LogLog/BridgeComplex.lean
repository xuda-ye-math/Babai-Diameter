import BabaiDiameter.LogLog.BridgeComplexPhase

/-! Complexify an orthogonal action and retain the real projection rank and quantitative bounds. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

open Complexification in
theorem complexify {G : Type} [Group G] {d : ℕ}
    (U : G →* (E d ≃ₗᵢ[ℝ] E d)) (P : E d →L[ℝ] E d)
    (idp : P.comp P = P) (sa : ContinuousLinearMap.adjoint P = P) :
    ∃ (A : G →* Matrix (Fin d) (Fin d) ℂ) (Q : Matrix (Fin d) (Fin d) ℂ),
      (∀ g, A g ∈ Matrix.unitaryGroup (Fin d) ℂ) ∧ IsStarProjection Q ∧
      Q.rank = Module.finrank ℝ (LinearMap.range P.toLinearMap) ∧
      (∀ g, (Q*A g-A g*Q).frobeniusNorm = √(hs2 (P.comp (U g).toContinuousLinearMap-
        (U g).toContinuousLinearMap.comp P))) ∧
      (∀ g (ζ : ℂ), ‖ζ‖ = 1 →
        min (√(hs2 ((U g).toContinuousLinearMap.comp P-P)))
          (√(hs2 ((U g).toContinuousLinearMap.comp P+P))) ≤ (A g*Q-ζ • Q).frobeniusNorm) := by
  refine ⟨action U,mat P,fun g => mat_unitary (U g),mat_projection P idp sa,
    mat_rank P idp sa,?_,?_⟩
  · intro g
    change (mat P*mat (U g).toContinuousLinearMap-
      mat (U g).toContinuousLinearMap*mat P).frobeniusNorm = _
    rw [←mat_mul,←mat_mul,←mat_sub,mat_norm]
  · intro g ζ h
    change _ ≤ (mat (U g).toContinuousLinearMap * mat P-ζ • mat P).frobeniusNorm
    rw [←mat_mul]
    exact phase_lower _ _ h

end BabaiDiameter.LogLog.Bridge
