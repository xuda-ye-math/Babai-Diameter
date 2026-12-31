import BabaiDiameter.LogLog.BridgeIntervalEndpoints

/-! Concatenation and splitting at the level of steps and their ordered differential products. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v w : E d} {L : List (Step G d)}

theorem pathCost_append (K L : List (Step G d)) :
    pathCost (K ++ L) = pathCost K + pathCost L := by
  simp only [pathCost,List.map_append,List.sum_append]

namespace Path

theorem append {u : E d} {K : List (Step G d)}
    (p : Path N U v w K) (q : Path N U w u L) :
    Path N U v u (K ++ L) := by
  induction p with
  | nil => exact q
  | cons a eqn equ _ ih => exact .cons a eqn equ (ih q)

theorem split {K : List (Step G d)} (p : Path N U v w (K ++ L)) :
    ∃ z, Path N U v z K ∧ Path N U z w L := by
  induction K generalizing v with
  | nil => exact ⟨v,.nil _,p⟩
  | cons a K ih =>
    rw [List.cons_append] at p
    cases p with
    | cons a eqn equ tail =>
      obtain ⟨z,p,q⟩ := ih tail
      exact ⟨z,.cons a eqn equ p,q⟩

theorem scale (p : Path N U v w L) {a : Step G d} (ha : a ∈ L) : a.s.N = N := by
  induction p with
  | nil => simp at ha
  | cons b eqn _ _ ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · exact eqn
    · exact ih h

theorem good (p : Path N U v w L) :
    ∀ q ∈ L.map Step.data, GoodDerivative N q.1 q.2 := by
  intro q h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  rw [← p.scale ha]
  exact a.good

theorem low (p : Path N U v w L) :
    ∀ q ∈ L.map Step.data, (N.R^(0.01:ℝ))⁻¹ ≤ q.1 := by
  intro q h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  rw [rpow_def_of_pos N.Rp,← exp_neg,show -(log N.R*0.01) = -log N.R/100 by ring]
  exact a.low (p.scale ha)

end Path

end BabaiDiameter.LogLog.Bridge
