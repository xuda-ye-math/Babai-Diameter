import BabaiDiameter.LogLog.BridgeIntervalBudget

/-! Distance, derivative and displacement estimates with the exact accumulated growth factor. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v w : E d} {L : List (Step G d)}

theorem forward_cons (a : Step G d) (L : List (Step G d)) :
    forward ((a::L).map Step.data) = (forward (L.map Step.data)).comp a.data.2 := rfl

theorem forward_nil : forward (([] : List (Step G d)).map Step.data) =
    ContinuousLinearMap.id ℝ (E d) := rfl

theorem applyPath_nil (x : E d) : applyPath ([] : List (Step G d)) x = x := rfl

theorem applyPath_cons (a : Step G d) (L : List (Step G d)) (x : E d) :
    applyPath (a::L) x = applyPath L (a.map x) := rfl

theorem pathFactor_propagate (a : Step G d) {x y z : ℝ}
    (h : y ≤ N.multiplier a.ε * x) (hy : pathFactor N (a::L) * x ≤ z) :
    pathFactor N L * y ≤ z := by
  rw [pathFactor_cons,mul_assoc] at hy
  exact (mul_le_mul_of_nonneg_left h (pathFactor_pos _ _).le).trans hy

theorem pathFactor_drop {x z : ℝ} (hx : 0 ≤ x) (h : pathFactor N L*x ≤ z) : x ≤ z :=
  (le_mul_of_one_le_left hx (pathFactor_one N L)).trans h

namespace Path
variable (p : Path N U v w L)
include p

theorem shift : ‖w-v‖ ≤ (L.length:ℝ)*N.power 1152 := by
  induction p with
  | nil => simp
  | @cons w L a eqn _ _ ih =>
    have m : ‖a.next - a.s.w‖ ≤ N.power 1152 := eqn ▸ a.move
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ a.next _).trans (add_le_add ih m)

theorem derivative : ‖forward (L.map Step.data)‖ ≤ pathFactor N L := by
  induction p with
  | nil => rw [forward_nil,pathFactor_nil]; exact ContinuousLinearMap.norm_id_le
  | cons a eqn _ _ ih =>
    rw [forward_cons,pathFactor_cons]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ih (a.derivative_norm eqn) (norm_nonneg _) (pathFactor_pos _ _).le)

theorem lipschitz (x y : E d) :
    ‖applyPath L x-applyPath L y‖ ≤ pathFactor N L * ‖x-y‖ := by
  induction p generalizing x y with
  | nil => rw [applyPath_nil,applyPath_nil,pathFactor_nil,one_mul]
  | cons a eqn _ _ ih =>
    rw [applyPath_cons,applyPath_cons,pathFactor_cons,mul_assoc]
    exact (ih _ _).trans (mul_le_mul_of_nonneg_left
      (a.lipschitz eqn x y) (pathFactor_pos _ _).le)

theorem displacement (g : G) :
    ‖U g w-w‖ ≤ pathFactor N L * ‖U g v-v‖ := by
  induction p with
  | nil => rw [pathFactor_nil,one_mul]
  | cons a eqn equ _ ih =>
    rw [pathFactor_cons,mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (a.orbit_norm eqn equ g)
      (pathFactor_pos _ _).le)

end Path

end BabaiDiameter.LogLog.Bridge
