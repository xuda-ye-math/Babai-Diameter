import BabaiDiameter.LogLog.BridgeIntervalTriangle

/-! A product rule for the commutator along an orbit. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Path
variable {d : ℕ}

theorem commutator_comp (C D U : E d →L[ℝ] E d) :
    √(hs2 ((C.comp D).comp U-U.comp (C.comp D))) ≤
      ‖D‖ * √(hs2 (C.comp U-U.comp C)) + ‖C‖ * √(hs2 (D.comp U-U.comp D)) := by
  have e : (C.comp D).comp U-U.comp (C.comp D) =
      (C.comp U-U.comp C).comp D + C.comp (D.comp U-U.comp D) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply,sub_apply,add_apply,map_sub]
    abel
  rw [e]
  apply (hs_triangle _ _).trans
  apply add_le_add
  · exact (sqrt_le_sqrt (hs2_right _ _)).trans_eq
      (by rw [sqrt_mul (sq_nonneg _),sqrt_sq (norm_nonneg _)])
  · exact (sqrt_le_sqrt (hs2_left _ _)).trans_eq
      (by rw [sqrt_mul (sq_nonneg _),sqrt_sq (norm_nonneg _)])

variable {G : Type} [Group G] [Fintype G]
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v w : E d} {L : List (Step G d)}

theorem intertwine (p : Path N U v w L) (g : G)
    (near : pathFactor N L*‖U g v-v‖ ≤ N.R^2) :
    let C := forward (L.map Step.data)
    √(hs2 (C.comp (U g).toContinuousLinearMap - (U g).toContinuousLinearMap.comp C)) ≤
      (L.length:ℝ)*pathFactor N L*(√N.J / N.power 1144) := by
  dsimp only
  induction p with
  | nil =>
    rw [forward_nil,ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id,sub_self]
    simp [hs2]
  | @cons w L a eqn equ tail ih =>
    have t := ih (pathFactor_propagate a (a.orbit_norm eqn equ g) near)
    have b := a.derivative_error eqn equ g (pathFactor_drop (norm_nonneg _) near)
    rw [forward_cons,List.length_cons,Nat.cast_add,Nat.cast_one,pathFactor_cons]
    refine accumulate_error (pathFactor_one _ _) (a.multiplier_one _)
      (div_nonneg (sqrt_nonneg _) (N.power_pos _).le) (commutator_comp _ _ _) ?_ ?_
    · exact (mul_le_mul (a.derivative_norm eqn) t (sqrt_nonneg _)
        (a.multiplier_pos _).le).trans_eq (by ring)
    · exact mul_le_mul tail.derivative b (sqrt_nonneg _) (pathFactor_pos _ _).le

end Path

end BabaiDiameter.LogLog.Bridge
