import BabaiDiameter.LogLog.BridgeVolumeChain

/-! The rank of a subspace surviving an entire chain of local differentials. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

theorem rank_limit (N : Scale) (L : List (ℝ × (E d →L[ℝ] E d)))
    (good : ∀ q ∈ L, GoodDerivative N q.1 q.2)
    (budget : log N.R ≤ (L.map Prod.fst).sum)
    (p : ℕ) (U : E p →ₗᵢ[ℝ] E d)
    (lower : ∀ x, ‖x‖ ≤ N.R^200 * ‖forward L (U x)‖) :
    (p:ℝ) * log N.R ≤ exp 600 * N.J := by
  by_contra! large
  have upper := Volume.chain L good large U.toLinearMap
  rw [U.normDet_eq_one,one_pow,mul_one] at upper
  have bottom := Volume.min_norm N ((forward L).toLinearMap.comp U.toLinearMap) lower
  have both := exp_le_exp.mp (bottom.trans upper)
  have pos := (mul_pos (exp_pos 600) N.Jp).trans large
  linarith only [both, pos, mul_le_mul_of_nonneg_left budget (Nat.cast_nonneg (α := ℝ) p)]

end BabaiDiameter.LogLog.Bridge
