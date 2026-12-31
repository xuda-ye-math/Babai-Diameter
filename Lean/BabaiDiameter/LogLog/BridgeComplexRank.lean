import BabaiDiameter.LogLog.BridgeComplexMatrix

/-! Trace on the image computes the projection rank, including the zero-dimensional case. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Complexification
variable {d : ℕ}

theorem mat_projection (P : E d →L[ℝ] E d) (idp : P.comp P = P)
    (sa : ContinuousLinearMap.adjoint P = P) : IsStarProjection (mat P) :=
  ⟨(mat_mul P P).symm.trans (congrArg mat idp),(mat_star P).trans (congrArg mat sa)⟩

theorem trace_range (P : E d →L[ℝ] E d) (idp : P.comp P = P) :
    LinearMap.trace ℝ (E d) P.toLinearMap =
      (Module.finrank ℝ (LinearMap.range P.toLinearMap):ℝ) := by
  let W := LinearMap.range P.toLinearMap
  let T := P.toLinearMap.rangeRestrict
  have e : T.comp W.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,hy⟩ := x.property
    apply Subtype.ext
    change P x.val = x.val
    rw [←hy]
    exact DFunLike.congr_fun idp y
  have t := LinearMap.trace_comp_comm' T W.subtype
  rw [e,LinearMap.trace_id] at t
  exact t

theorem mat_trace (P : E d →L[ℝ] E d) :
    (mat P).trace = ((LinearMap.trace ℝ (E d) P.toLinearMap:ℝ) : ℂ) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (basis d),mat,Matrix.trace,Matrix.trace,
    Complex.ofReal_sum]
  rfl

theorem mat_rank (P : E d →L[ℝ] E d) (idp : P.comp P = P)
    (sa : ContinuousLinearMap.adjoint P = P) :
    (mat P).rank = Module.finrank ℝ (LinearMap.range P.toLinearMap) := by
  have h := mat_trace P
  rw [(mat_projection P idp sa).trace_eq_rank,trace_range P idp,Complex.ofReal_natCast] at h
  exact_mod_cast h

theorem mat_unitary (A : E d ≃ₗᵢ[ℝ] E d) :
    mat A.toContinuousLinearMap ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  have h : A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (E d) := by
    apply ContinuousLinearMap.ext
    exact A.symm_apply_apply
  have ad : ContinuousLinearMap.adjoint A.toContinuousLinearMap = A.symm.toContinuousLinearMap :=
    LinearIsometryEquiv.adjoint_eq_symm A
  rw [Matrix.mem_unitaryGroup_iff',mat_star,ad,←mat_mul,h,mat_id]

def action {G : Type} [Group G] (U : G →* (E d ≃ₗᵢ[ℝ] E d)) :
    G →* Matrix (Fin d) (Fin d) ℂ where
  toFun g := mat (U g).toContinuousLinearMap
  map_one' := (congrArg mat (Road.Joint.act_one U)).trans mat_id
  map_mul' g h := (congrArg mat (Road.Joint.act_mul U g h)).trans (mat_mul _ _)

end Complexification

end BabaiDiameter.LogLog.Bridge
