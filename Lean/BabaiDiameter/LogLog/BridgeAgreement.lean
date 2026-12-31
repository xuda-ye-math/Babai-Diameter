import BabaiDiameter.LogLog.BridgeOverlap

/-! Agreement of local maps and their differentials on overlaps. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {G : Type} [Group G] [Fintype G] {d : ℕ} (s : Frame G d) {σ ε t : ℝ}

theorem Scale.T_eq (N : Scale) : N.T = N.R^1153 := N.power_eq 1153

namespace Frame

def B (ε t : ℝ) (g : G) (x : E d) :=
  s.U g (s.K.B s.N.c ε t ((s.U g).symm x))

theorem B_body (adm : s.Admissible σ ε t) (g : G) :
    s.B ε t g = (s.body g).B s.N.c ε t :=
  (s.K.B_rotate (s.U g) s.N.cp adm.1.ep t).symm

theorem B_derivative (adm : s.Admissible σ ε t) (g : G) (x : E d) :
    HasFDerivAt (s.B ε t g) (fderiv ℝ (s.B ε t g) x) x := by
  rw [s.B_body adm]
  exact ((s.body g).B_derivative s.N.cp adm.1.ep adm.1.tp x).differentiableAt.hasFDerivAt

theorem B_norm (adm : s.Admissible σ ε t) (g : G) (x : E d) :
    ‖fderiv ℝ (s.B ε t g) x‖ ≤ 1+ε*s.N.ξ := by
  rw [s.B_body adm]
  exact (s.body g).B_derivative_norm adm.1.ep adm.1.tp s.N.ξp.le rfl x

end Frame

theorem rotation (into : s.orbit.Cover) (adm : s.Admissible σ ε t) :
    ∀ g h : G, ∀ x : E d, ‖x-s.U g s.w‖ ≤ s.N.T → ‖x-s.U h s.w‖ ≤ s.N.T →
      ‖s.B ε t g x-s.B ε t h x‖ +
        √(∑ i : Fin d, ‖(fderiv ℝ (s.B ε t g) x-fderiv ℝ (s.B ε t h) x)
          (EuclideanSpace.single i 1)‖^2) ≤ exp (-s.N.J*s.N.R/8) := by
  intro g h x gx hx
  rw [s.B_body adm g,s.B_body adm h]
  have b := s.overlap_error into adm gx hx
  exact ((s.body g).total_stability (s.body h) s.N.cp s.N.c2 adm.1.ep adm.1.e1
    adm.1.tp s.N.beta_pos.le b).trans adm.1.total_error

end BabaiDiameter.LogLog.Bridge
