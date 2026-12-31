import BabaiDiameter.LogLog.BridgeDecay

/-! A common projection sample for two overlapping rotated bodies.
Only the rotated bad set contributes to the mean-square discrepancy. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Frame

variable {G : Type} [Group G] [Fintype G] {d : ℕ} (s : Frame G d)
  {σ ε t : ℝ} {x z : E d} {g h : G}

def body (g : G) := s.K.rotate (s.U g)

def bad (g : G) := (s.U g).symm ⁻¹' s.orbit.goodᶜ

omit [Fintype G] in
theorem bad_measurable (g : G) : MeasurableSet (s.bad g) :=
  s.orbit.good_measurable.compl.preimage (s.U g).symm.continuous.measurable

omit [Fintype G] in
theorem bad_small (into : s.orbit.Cover) (g : G) :
    (stdGaussian (E d)).real (s.bad g) ≤ exp (-s.N.J*s.N.R/2) := by
  have eq : (stdGaussian (E d)).real (s.bad g) = (stdGaussian (E d)).real s.orbit.goodᶜ := by
    rw [bad,measureReal_def,← Measure.map_apply (s.U g).symm.continuous.measurable
      s.orbit.good_measurable.compl,stdGaussian_map,measureReal_def]
  exact eq.le.trans (s.orbit.Z_tail into)

theorem projection_pullback (g h : G) (y : E d) :
    (s.U g).symm ((s.body g).V s.N.c y-(s.body h).V s.N.c y) =
      s.K.V s.N.c ((s.U g).symm y) -
        (s.body (g⁻¹*h)).V s.N.c ((s.U g).symm y) := by
  unfold body
  rw [map_sub,s.V_relative g h,s.K.V_pullback (s.U g),LinearIsometryEquiv.symm_apply_apply]

theorem projection_distance (gx : ‖x-s.U g s.w‖ ≤ s.N.T) (hx : ‖x-s.U h s.w‖ ≤ s.N.T)
    (y : E d) : ‖(s.body g).V s.N.c y-(s.body h).V s.N.c y‖ ≤ 4*s.N.L := by
  rw [← (s.U g).symm.norm_map ((s.body g).V s.N.c y-(s.body h).V s.N.c y),
    s.projection_pullback g h]
  exact s.V_distance (s.intermediate_relative (s.orbit.nearby_label gx hx)) _

theorem rotated_solve_near (adm : s.Admissible σ ε t) (gx : ‖x-s.U g s.w‖ ≤ s.N.T) :
    ‖(s.U g).symm ((s.body g).solve s.N.c ε t x)-s.orbit.p‖ ≤ 3*s.N.A*s.N.T := by
  rw [body,s.K.solve_pullback _ s.N.cp adm.1.ep]
  apply s.solve_near adm
  rw [← (s.U g).norm_map ((s.U g).symm x-s.w),map_sub,LinearIsometryEquiv.apply_symm_apply]
  exact gx

theorem projection_agree (into : s.orbit.Cover) (adm : s.Admissible σ ε t)
    (gx : ‖x-s.U g s.w‖ ≤ s.N.T) (hx : ‖x-s.U h s.w‖ ≤ s.N.T) (hz : z ∉ s.bad g) :
    let y := (s.body g).solve s.N.c ε t x
    (s.body g).V s.N.c (y+√t • z) - (s.body h).V s.N.c (y+√t • z) = 0 := by
  intro y
  have good : (s.U g).symm z ∈ s.orbit.good := not_not.mp hz
  have hy := s.rotated_solve_near adm gx
  have ip := s.intermediate_relative (s.orbit.nearby_label gx hx)
  apply (s.U g).symm.injective
  rw [s.projection_pullback g h,map_zero,map_add,map_smul]
  exact sub_eq_zero.mpr ((s.V_core into adm hy good s.K_intermediate).trans
    (s.V_core into adm hy good ip).symm)

theorem overlap_error (into : s.orbit.Cover) (adm : s.Admissible σ ε t)
    (gx : ‖x-s.U g s.w‖ ≤ s.N.T) (hx : ‖x-s.U h s.w‖ ≤ s.N.T) :
    (s.body g).discrepancy (s.body h) s.N.c t ((s.body g).solve s.N.c ε t x) ≤
      s.N.beta^2 := by
  let y := (s.body g).solve s.N.c ε t x
  have i := (s.body g).discrepancy_int (s.body h) s.N.c t y
  have j := (integrable_const (μ:=stdGaussian (E d)) ((4*s.N.L)^2)).indicator
    (s.bad_measurable g)
  refine (integral_mono i j ?_).trans ?_
  · intro z
    by_cases b : z ∈ s.bad g
    · rw [indicator_of_mem b]
      exact pow_le_pow_left₀ (norm_nonneg _) (s.projection_distance gx hx _) _
    · dsimp only [y]
      rw [indicator_of_notMem b,s.projection_agree into adm gx hx b,norm_zero]
      exact le_of_eq (by norm_num)
  · rw [integral_indicator (s.bad_measurable g),setIntegral_const,smul_eq_mul,s.N.beta_sq,mul_comm]
    exact mul_le_mul_of_nonneg_left (s.bad_small into g) (sq_nonneg _)

end Frame

end BabaiDiameter.LogLog.Bridge
