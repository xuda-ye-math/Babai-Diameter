import BabaiDiameter.LogLog.BridgeSegmentExtend

/-! The spectral projection for a complete segment, with its equivariance on short displacements. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v w : E d} {L : List (Step G d)}

theorem Path.suffix_derivative (p : Path N U v w L) (budget : pathCost L ≤ N.allowance)
    (a b : List (ℝ × (E d →L[ℝ] E d))) (h : a ++ b = L.map Step.data) :
    ‖forward b‖ ≤ N.R^(0.001:ℝ) := by
  obtain ⟨K,M,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp h.symm
  obtain ⟨z,_,q⟩ := p.split
  rw [pathCost_append] at budget
  exact q.derivative_le ((le_add_of_nonneg_left (pathCost_nonneg K)).trans budget)

theorem Scale.segment_room (N : Scale) : log N.R+1 ≤ N.allowance :=
  le_mul_of_one_le_left (by linarith only [N.log_pos]) (by linarith only [N.mp] : 1 ≤ 2*(N.m:ℝ))

theorem segment_strip {G : Type} [Group G] [Fintype G] {d : ℕ}
    {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v w : E d} {L : List (Step G d)}
    (p : Path N U v w L) (lo : Real.log N.R ≤ pathCost L)
    (hi : pathCost L ≤ Real.log N.R+1) :
    let C := forward (L.map Step.data)
    ∃ P : E d →L[ℝ] E d, P.comp P = P ∧ ContinuousLinearMap.adjoint P = P ∧
      (Module.finrank ℝ (LinearMap.range P.toLinearMap) : ℝ) * log N.R ≤ exp 600 * N.J ∧
      √(hs2 (C - P.comp C)) ≤ √N.J / N.R^87 ∧
      ∀ g : G, ‖U g v-v‖ ≤ N.R^(1.1:ℝ) →
        √(hs2 (P.comp (U g).toContinuousLinearMap-(U g).toContinuousLinearMap.comp P)) ≤
          √N.J / N.R^250 := by
  have budget := hi.trans N.segment_room
  obtain ⟨P,hp,ha,rank,err,comm⟩ :=
    strip N (L.map Step.data) p.good p.low lo (p.suffix_derivative budget)
  exact ⟨P,hp,ha,rank,err,fun g hg => comm (U g) (p.intertwine_le budget g hg)⟩

end BabaiDiameter.LogLog.Bridge
