import BabaiDiameter.LogLog.BridgeRoadChain

/-! Select a spectral projection and retain its differential for each stage. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Road
variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v : E d} {f : ℝ}

structure Stage (N : Scale) (U : G →* (E d ≃ₗᵢ[ℝ] E d)) (w : ℕ → E d)
    (b : ℕ) (L : List (Step G d)) (P : E d →L[ℝ] E d) : Prop where
  path : Path N U (w b) (w (b+1)) L
  budget : pathCost L ≤ N.allowance
  proj : P.comp P = P ∧ ContinuousLinearMap.adjoint P = P ∧
    (Module.finrank ℝ (LinearMap.range P.toLinearMap):ℝ)*log N.R ≤ exp 600*N.J
  residual : √(hs2 (forward (L.map Step.data) - P.comp (forward (L.map Step.data)))) ≤
    √N.J/N.R^87
  comm : ∀ g : G, ‖U g (w b)-w b‖ ≤ N.R^(1.1:ℝ) →
    √(hs2 (P.comp (U g).toContinuousLinearMap-(U g).toContinuousLinearMap.comp P)) ≤
      √N.J/N.R^250

structure Stages (N : Scale) (U : G →* (E d ≃ₗᵢ[ℝ] E d)) (v : E d) where
  w : ℕ → E d
  start : w 0 = v
  chain : Chain N U w (2*N.m)
  L : ℕ → List (Step G d)
  P : ℕ → E d →L[ℝ] E d
  stage : ∀ b < 2*N.m, Stage N U w b (L b) (P b)

theorem stages (step : CanStep N U v) : Nonempty (Stages N U v) := by
  obtain ⟨w,h0,c⟩ := build step (2*N.m) le_rfl
  have pick (b : ℕ) : ∃ L P, b < 2*N.m → Stage N U w b L P := by
    by_cases hb : b < 2*N.m
    · obtain ⟨L,p,lo,hi⟩ := c b hb
      obtain ⟨P,pp,pa,rank,err,comm⟩ := segment_strip p lo hi
      exact ⟨L,P,fun _ => ⟨p,hi.trans N.segment_room,⟨pp,pa,rank⟩,err,comm⟩⟩
    · exact ⟨[],0,fun h => (hb h).elim⟩
  choose L P h using pick
  exact ⟨⟨w,h0,c,L,P,h⟩⟩

namespace Stages
variable (s : Stages N U v)

def z (i : ℕ) := s.w (2*i)

theorem zero : s.z 0 = v := s.start

theorem shift (i : ℕ) (hi : i ≤ N.m) : ‖s.z i-v‖ ≤ N.R^1153 := by
  have h : 2*i ≤ 2*N.m := by omega
  obtain ⟨L,p,c⟩ := s.chain.join (Nat.zero_le _) h
  rw [s.start] at p
  exact p.shift_le (c.trans (cost h))

theorem growth (i j : ℕ) (ij : i ≤ j) (hj : j ≤ 2*N.m) (g : G) :
    ‖U g (s.w j)-s.w j‖ ≤ N.growth*‖U g (s.w i)-s.w i‖ := by
  obtain ⟨L,p,c⟩ := s.chain.join ij hj
  exact p.displacement_le (c.trans (cost hj)) g

theorem lip (i j : ℕ) (ij : i ≤ j) (hj : j ≤ N.m) (g : G) :
    ‖U g (s.z j)-s.z j‖ ≤ N.growth*‖U g (s.z i)-s.z i‖ :=
  s.growth (2*i) (2*j) (by omega) (by omega) g

end Stages
end Road

end BabaiDiameter.LogLog.Bridge
