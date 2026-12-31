import BabaiDiameter.LogLog.BridgeRoadReady

/-! A family of paired segments with simultaneous contraction tests on their spectral projections. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

structure Road {G : Type} [Group G] [Fintype G] {d : ℕ}
    (N : Scale) (U : G →* (E d ≃ₗᵢ[ℝ] E d)) (v : E d) (f : ℝ) where
  z : ℕ → E d
  P : ℕ → E d →L[ℝ] E d
  start : z 0 = v
  shift : ∀ i, i ≤ N.m → ‖z i-v‖ ≤ N.R^1153
  lip : ∀ i j, i ≤ j → j ≤ N.m → ∀ g,
    ‖U g (z j)-z j‖ ≤ N.R^(0.001:ℝ)*‖U g (z i)-z i‖
  proj : ∀ b, b < 2*N.m →
    (P b).comp (P b) = P b ∧ ContinuousLinearMap.adjoint (P b) = P b ∧
    (Module.finrank ℝ (LinearMap.range (P b).toLinearMap):ℝ)*log N.R ≤ exp 600*N.J
  comm : ∀ i b, 2*i ≤ b → b < 2*N.m → ∀ g, ‖U g (z i)-z i‖ ≤ N.R →
    √(hs2 ((P b).comp (U g).toContinuousLinearMap-(U g).toContinuousLinearMap.comp (P b))) ≤
      √f/N.R^250
  pair : ∀ i, i < N.m → ∀ r : ℝ, 0 < r → r ≤ N.R^(0.335:ℝ) →
    ∀ F : Finset G, (F.card:ℝ) ≤ N.R^(0.002:ℝ) →
    ∀ (x : G) (Y : Finset G), Y.Nonempty →
    (N.R^4 < f → log ((Vtlean.NonVN.ball Y ⌈N.R^30⌉₊).card:ℝ) ≤ 2*f) →
    (∀ u ∈ F, ∀ g, g = x ∨ g ∈ Y →
      let y := u*g*u⁻¹
      ‖U y (z i)-z i‖ ≤ r ∧ ∀ b, 2*i ≤ b → b < 2*i+2 →
        √(hs2 ((U y).toContinuousLinearMap.comp (P b)-P b)) ≤ √f/N.R^84) →
    ∃ A : Finset G, A ⊆ Y ∧ A.Nonempty ∧ log (Y.card:ℝ)-f/N.R^2 ≤ log (A.card:ℝ) ∧
      ∀ u ∈ F, ∀ y ∈ A, ∀ t ∈ A,
        ‖U (u*((t⁻¹*x*t)⁻¹*(y⁻¹*x*y))*u⁻¹) (z (i+1))-z (i+1)‖ ≤ r/N.R^3

variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v : E d} {f : ℝ}

theorem road (step : CanStep N U v) (large : N.J ≤ f) : Nonempty (Road N U v f) := by
  classical
  obtain ⟨s⟩ := Road.stages step
  refine ⟨⟨s.z,s.P,s.zero,s.shift,s.lip,fun b hb => (s.stage b hb).proj,s.comm large,?_⟩⟩
  intro i hi r rp hr F fk x Y ne size a
  have h := s.stage (2*i) (by omega)
  have k := s.stage (2*i+1) (by omega)
  have test (u : G) (hu : u ∈ F) (g : G) (hg : g ∈ insert x Y) :
      Ready U (s.z i) (s.C (2*i)) (s.C (2*i+1)) r (√f/N.R^80) (u*g*u⁻¹) := by
    obtain ⟨e,b⟩ := a u hu g (Finset.mem_insert.mp hg)
    exact s.ready large hi hr _ e b
  have result := contract h.path k.path h.budget k.budget large rp hr F fk x Y ne size test
  have eq : s.z (i+1) = s.w (2*i+1+1) := by rw [Road.Stages.z,show 2*(i+1) = 2*i+1+1 by omega]
  rw [eq]
  exact result

end BabaiDiameter.LogLog.Bridge
