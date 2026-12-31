import BabaiDiameter.LogLog.BridgeStripBudget

/-! One threshold suffices for the Hilbert–Schmidt bounds against all isometries. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Strip
open ContinuousLinearMap

variable {d : ℕ} {A C : E d →L[ℝ] E d}

variable {N : Scale} {L : List (ℝ × (E d →L[ℝ] E d))}

theorem Diag.commutator (q : Diag (gram C)) {θ : ℝ}
    (count : N.power 518 * (q.band θ (gap N)).card ≤ N.R*N.J)
    (cs : ‖C‖ ≤ N.R) (U : E d ≃ₗᵢ[ℝ] E d)
    (hs : √(hs2 (comm C U.toContinuousLinearMap)) ≤ √N.J/N.R^1140) :
    √(hs2 (comm (q.P θ) U.toContinuousLinearMap)) ≤ √N.J/N.R^250 := by
  rw [norm_budget] at hs ⊢
  apply (q.gram_comm θ U (gap_pos N)).trans
  apply (add_le_add (small_count N (Nat.cast_nonneg _) count)
    (far_cost N (norm_nonneg _) cs hs)).trans_eq
  change N.J / (2*N.power 500) + N.J / (2*N.power 500) = N.J / N.power 500
  ring

theorem Diag.truncate (q : Diag (gram (forward L))) (good : ∀ p ∈ L, GoodDerivative N p.1 p.2)
    (lo : ∀ p ∈ L, (N.R^(0.01:ℝ))⁻¹ ≤ p.1)
    (budget : log N.R ≤ (L.map Prod.fst).sum)
    (lip : ∀ u v : List (ℝ × (E d →L[ℝ] E d)), u ++ v = L → ‖forward v‖ ≤ N.R^(0.001:ℝ))
    {θ : ℝ} (hθ : θ ∈ Icc (base N) (2*base N)) :
    √(hs2 (forward L - (q.P θ).comp (forward L))) ≤ √N.J / N.R^87 := by
  rw [norm_budget]
  exact (residual_hs good lo budget lip q ((base_pos N).le.trans hθ.1)).trans
    (residual_cost N hθ.2)

end Strip

end BabaiDiameter.LogLog.Bridge
