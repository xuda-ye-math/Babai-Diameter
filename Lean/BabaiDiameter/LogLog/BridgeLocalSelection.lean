import BabaiDiameter.LogLog.BridgeConvexTest

/-! Existence of admissible local parameters at the prescribed scales. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {G : Type} [Group G] [Fintype G] {d : ℕ}

namespace Frame
variable (s : Frame G d)

def Admissible (σ ε t : ℝ) :=
  s.N.Window σ ε t ∧
  LinearMap.trace ℝ (E d) (s.K.D s.N.c t (s.K.solve s.N.c ε t s.w)).toLinearMap +
    ε/σ^2 * ‖s.K.solve s.N.c ε t s.w-s.w‖^2 ≤ 50000*s.N.J/log s.N.R

theorem exists_admissible (into : s.orbit.Cover) : ∃ σ ε t, s.Admissible σ ε t := by
  obtain ⟨τ,ε,u,lo,hi,el,eh,budget⟩ :=
    parameters (s.orbit.region_closed s.N.L) (s.orbit.region_convex s.N.L)
      (s.orbit.region_inside s.N.L) s.N.Jp s.N.log_pos (likelihood s.orbit into)
  obtain ⟨sl,sh⟩ := s.N.sigma_range lo hi
  have ep := (exp_pos _).trans_le el
  have j := (div_pos s.N.Jp s.N.log_pos).le
  rw [mul_div_assoc] at budget
  obtain ⟨t,interval,b⟩ := s.K.selection s.N.c1 s.N.c2 ep eh (s.N.sigma_pos τ)
    j s.N.ρp.le s.center_mem s.orbit.p_close s.orbit.p_angle (s.N.center_budget sl el)
    (show (dilate (s.orbit.region s.N.L) τ).Nonempty from
      ⟨0,by
        change exp (-τ) • (0:E d) ∈ s.orbit.region s.N.L
        rw [smul_zero]
        exact interior_subset (s.orbit.region_inside s.N.L)⟩)
    (s.trial_comparison lo hi) budget
  refine ⟨s.N.sigma τ,ε,t,⟨sl,sh,el,eh,interval⟩,?_⟩
  rw [mul_div_assoc]
  exact b

end Frame

end BabaiDiameter.LogLog.Bridge
