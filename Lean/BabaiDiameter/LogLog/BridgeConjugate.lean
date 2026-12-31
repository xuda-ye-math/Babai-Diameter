import BabaiDiameter.LogLog.BridgeCommon

/-! Orthogonal equivariance of the projection, the heat average and
the regularized inverse map. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Body

variable {d : ℕ} (K : Body d) (U : E d ≃ₗᵢ[ℝ] E d)

def rotate : Body d where
  carrier := U '' K.carrier
  compact := K.compact.image U.continuous
  convex := K.convex.linear_image U.toLinearEquiv.toLinearMap
  ne := K.ne.image _

theorem proj_rotate (x : E d) : (K.rotate U).proj (U x) = U (K.proj x) := by
  apply ((K.rotate U).proj_eq_iff _ _).mpr
  refine ⟨⟨_,K.proj_mem x,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  rw [← map_sub,← map_sub,U.inner_map_map]
  exact K.proj_ineq x _ hy

theorem V_rotate (c : ℝ) (x : E d) : (K.rotate U).V c (U x) = U (K.V c x) := by
  unfold V
  rw [← map_smul,K.proj_rotate]

theorem V_pullback (c : ℝ) (x : E d) : (K.rotate U).V c x = U (K.V c (U.symm x)) := by
  rw [← K.V_rotate,U.apply_symm_apply]

theorem smooth_rotate (c t : ℝ) (x : E d) :
    (K.rotate U).smooth c t (U x) = U (K.smooth c t x) := by
  have eq : (K.rotate U).smooth c t (U x) =
      ∫ z, (K.rotate U).V c (U x + √t • U z) ∂stdGaussian (E d) := by
    have i := integral_map (μ:=stdGaussian (E d)) U.continuous.measurable.aemeasurable
      ((K.rotate U).V_sample c t (U x)).aestronglyMeasurable
    rw [stdGaussian_map] at i
    exact i
  rw [eq]
  simp_rw [← map_smul,← map_add,K.V_rotate]
  exact U.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm (K.V_int c √t x)

theorem solve_rotate {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) (t : ℝ) (x : E d) :
    (K.rotate U).solve c ε t (U x) = U (K.solve c ε t x) := by
  symm
  apply ((K.rotate U).solve_iff hc he t _ _).mp
  rw [K.smooth_rotate,← map_smul,← map_add,K.solve_equation hc he,map_smul]

theorem solve_pullback {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) (t : ℝ) (x : E d) :
    U.symm ((K.rotate U).solve c ε t x) = K.solve c ε t (U.symm x) := by
  apply U.injective
  rw [U.apply_symm_apply,← K.solve_rotate U hc he,U.apply_symm_apply]

theorem B_rotate {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) (t : ℝ) :
    (K.rotate U).B c ε t = fun x => U (K.B c ε t (U.symm x)) := by
  funext x
  unfold B
  rw [← K.solve_pullback U hc he,← K.smooth_rotate,U.apply_symm_apply]

end Body

end BabaiDiameter.LogLog.Bridge
