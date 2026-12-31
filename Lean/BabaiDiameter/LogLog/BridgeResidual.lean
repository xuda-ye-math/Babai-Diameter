import BabaiDiameter.LogLog.BridgeGap

/-! On the good event the residual of the inner-hull projection
strictly separates the distant generators from the center. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Frame
variable {G : Type} [Group G] [Fintype G] {d : ℕ} (s : Frame G d)
  {σ ε t : ℝ} {y z : E d}

def core := s.orbit.poly (s.N.L/2) (half_pos s.N.Lp).le

theorem core_center : s.orbit.p ∈ s.core.carrier := s.orbit.hull_center (half_pos s.N.Lp).le

theorem core_shift (into : s.orbit.Cover) (h : s.Admissible σ ε t)
    (hy : ‖y-s.orbit.p‖ ≤ 3*s.N.A*s.N.T) (hz : z ∈ s.orbit.good) :
    ‖s.core.V s.N.c (y+√t • z)-s.orbit.p‖ ≤ 53*s.N.A^2*s.N.T := by
  have le : s.N.L/2 ≤ s.orbit.L+3*s.orbit.T := by
    change s.N.L/2 ≤ s.N.L+3*s.N.T
    linarith only [s.N.Lp,s.N.Tp]
  obtain ⟨a,_,b⟩ := s.core.spread s.core_center s.N.ρp.le s.N.ξp
    (show s.N.c = 1+s.N.ξ from rfl) h.1.tp (s.orbit.Z_nonneg into)
    (s.orbit.hull_control into le) y z
  exact (a.trans b).trans (s.N.bound_spread hy (h.1.time_noise hz))

theorem far_noise (into : s.orbit.Cover) (hz : z ∈ s.orbit.good)
    {g : G} (hg : g ∈ s.orbit.A (s.N.L+3*s.N.T)) (far : s.N.L/2 < ‖s.orbit.b g‖)
    (h : s.Admissible σ ε t) :
    √t * ⟪z,s.orbit.b g⟫ ≤ 4*s.N.T*‖s.orbit.b g‖ := by
  have hh : ‖s.orbit.b g‖+4*s.orbit.ρ ≤ 2*‖s.orbit.b g‖ := by
    change ‖s.orbit.b g‖+4*s.N.ρ ≤ _
    linarith only [s.N.tiny,s.N.wide,far]
  have a := ((le_abs_self _).trans (s.orbit.noise_first into hg z)).trans
    (mul_le_mul_of_nonneg_left hh (by positivity))
  have m := h.1.time_noise (show s.orbit.ZNoise z ≤ s.N.J*s.N.R from hz)
  rw [sqrt_mul h.1.tp.le] at m
  linarith only [mul_le_mul_of_nonneg_left a (sqrt_nonneg t),
    mul_le_mul_of_nonneg_right m (norm_nonneg (s.orbit.b g))]

omit [Fintype G] in
theorem residual_expansion (y z v : E d) (t : ℝ) (g : G) :
    ⟪s.N.c • (y+√t • z) - v,s.orbit.b g⟫ =
      -s.N.ξ*‖s.orbit.b g‖^2/2 + s.N.c * ⟪y-s.orbit.p,s.orbit.b g⟫ +
      s.N.c*(√t * ⟪z,s.orbit.b g⟫) + ⟪s.orbit.p-v,s.orbit.b g⟫ := by
  rw [inner_sub_left,real_inner_smul_left,inner_add_left,real_inner_smul_left,
    inner_sub_left,inner_sub_left,Scale.c]
  linarith only [congrArg (fun a => s.N.ξ*a) (s.orbit.p_inner g)]

theorem far_residual (into : s.orbit.Cover) (h : s.Admissible σ ε t)
    (hy : ‖y-s.orbit.p‖ ≤ 3*s.N.A*s.N.T) (hz : z ∈ s.orbit.good)
    {g : G} (hg : g ∈ s.orbit.A (s.N.L+3*s.N.T)) (far : s.N.L/2 < ‖s.orbit.b g‖) :
    ⟪s.N.c • (y+√t • z) - s.core.V s.N.c (y+√t • z),s.orbit.b g⟫ < 0 := by
  let v := s.core.V s.N.c (y+√t • z)
  have m : ‖s.orbit.p-v‖ ≤ 53*s.N.A^2*s.N.T := by
    rw [norm_sub_rev]
    exact s.core_shift into h hy hz
  have k := s.N.gap_far hy le_rfl far m
  have b := mul_lt_mul_of_pos_right k ((half_pos s.N.Lp).trans far)
  rw [s.residual_expansion]
  linarith only [b,mul_le_mul_of_nonneg_left (real_inner_le_norm (y-s.orbit.p)
    (s.orbit.b g)) s.N.cp.le,mul_le_mul_of_nonneg_left (s.far_noise into hz hg far h)
    s.N.cp.le,real_inner_le_norm (s.orbit.p-v) (s.orbit.b g)]

end Frame

end BabaiDiameter.LogLog.Bridge
