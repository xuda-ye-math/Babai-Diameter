import BabaiDiameter.LogLog.BridgeIntervalRandomStep

/-! Random Taylor errors propagate through the deterministic maps along a path. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Path
variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v w : E d} {L : List (Step G d)}

theorem random (p : Path N U v w L)
    {r : ℝ} (rp : 0 < r) (hi : r ≤ N.R^(0.4:ℝ))
    (x : E d) (near : pathFactor N L * ‖x‖ ≤ 100*N.R^(0.001:ℝ)*r)
    (A : E d →L[ℝ] E d) (op : pathFactor N L * ‖A‖ ≤ N.R^(0.001:ℝ))
    {ι : Type} [Fintype ι] (μ : Law ι) (b : ι → E d)
    (proxy : Proxy μ b (N.R^45/N.J)) (bounded : ∀ i, ‖b i‖ ≤ 100) :
    √(μ.ex (fun i => ‖rayError (applyPath L) (forward (L.map Step.data)) x A r (b i)‖^2)) ≤
      (L.length:ℝ)*pathFactor N L*(r/N.power 200) := by
  induction p generalizing x A with
  | nil => simp [rayError,applyPath_nil,forward,Law.ex_const]
  | @cons w L a eqn equ tail ih =>
    let C := forward (L.map Step.data)
    let D := a.data.2
    have hp := (div_pos rp (N.power_pos 200)).le
    have m : ‖D.comp A‖ ≤ N.multiplier a.ε * ‖A‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (a.derivative_norm eqn) (norm_nonneg _))
    have t := ih (a.map x) (pathFactor_propagate a (a.map_norm eqn x) near)
      (D.comp A) (pathFactor_propagate a m op)
    have e := a.direction_error eqn rp hi x (pathFactor_drop (norm_nonneg _) near)
      A (pathFactor_drop (norm_nonneg _) op) μ b proxy bounded
    have k := law_lipschitz μ _ _ (pathFactor_pos N L).le
      (fun i => tail.ray_transport a.map D x A r (b i))
    have h := law_triangle μ _ _ _
      (fun i => ray_sum (applyPath L) a.map C D x A r (b i))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,pathFactor_cons]
    refine accumulate_error (pathFactor_one _ _) (a.multiplier_one _) hp h ?_ ?_
    · exact t.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) (pathFactor_pos _ _).le)
          (a.multiplier_one _)) hp)
    · exact k.trans (mul_le_mul_of_nonneg_left e (pathFactor_pos _ _).le)

end Path

end BabaiDiameter.LogLog.Bridge
