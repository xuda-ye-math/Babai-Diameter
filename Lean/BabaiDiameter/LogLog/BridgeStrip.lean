import BabaiDiameter.LogLog.BridgeStripEstimate

/-! Truncation of a regularized product at a common spectral strip. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

theorem strip {d : ℕ} (N : Scale) (L : List (ℝ × (E d →L[ℝ] E d)))
    (good : ∀ p ∈ L, GoodDerivative N p.1 p.2)
    (lo : ∀ p ∈ L, (N.R^(0.01:ℝ))⁻¹ ≤ p.1)
    (budget : log N.R ≤ (L.map Prod.fst).sum)
    (lip : ∀ u v : List (ℝ × (E d →L[ℝ] E d)), u ++ v = L → ‖forward v‖ ≤ N.R^(0.001:ℝ)) :
    ∃ P : E d →L[ℝ] E d, P.comp P = P ∧ ContinuousLinearMap.adjoint P = P ∧
      (Module.finrank ℝ (LinearMap.range P.toLinearMap) : ℝ) * log N.R ≤ exp 600 * N.J ∧
      √(hs2 (forward L - P.comp (forward L))) ≤ √N.J / N.R^87 ∧
      ∀ U : E d ≃ₗᵢ[ℝ] E d,
        √(hs2 ((forward L).comp U.toContinuousLinearMap -
          U.toContinuousLinearMap.comp (forward L))) ≤ √N.J / N.R^1140 →
        √(hs2 (P.comp U.toContinuousLinearMap - U.toContinuousLinearMap.comp P)) ≤
          √N.J / N.R^250 := by
  let q := Strip.diagonalize (Strip.gram_sym (forward L))
  obtain ⟨θ,hθ,count⟩ := q.select good budget
  have cs := (lip [] L rfl).trans (Strip.lip_one N)
  exact ⟨q.P θ, q.P_idem θ, q.P_adjoint θ, q.projection_rank good budget hθ.1,
    q.truncate good lo budget lip hθ, q.commutator count cs⟩

end BabaiDiameter.LogLog.Bridge
