import BabaiDiameter.LogLog.BridgeStripResidual

/-! Passing the commutator bound from a product to its left Gram operator. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Strip
open ContinuousLinearMap

variable {d : ℕ} {A C : E d →L[ℝ] E d}

def comm (A V : E d →L[ℝ] E d) := A.comp V - V.comp A

theorem iso_bound (U : E d ≃ₗᵢ[ℝ] E d) : ‖U.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖U v‖ ≤ _
  rw [LinearIsometryEquiv.norm_map,one_mul]

theorem comm_adjoint (C : E d →L[ℝ] E d) (U : E d ≃ₗᵢ[ℝ] E d) :
    hs2 (comm (adjoint C) U.toContinuousLinearMap) ≤ hs2 (comm C U.toContinuousLinearMap) := by
  let V := U.toContinuousLinearMap
  have eq : comm (adjoint C) V = V.comp ((adjoint (comm C V)).comp V) := by
    have e : adjoint V = U.symm.toContinuousLinearMap := U.adjoint_eq_symm
    rw [comm,comm,map_sub,adjoint_comp,adjoint_comp,e]
    apply ContinuousLinearMap.ext
    intro x
    simp only [sub_apply,comp_apply,map_sub]
    change adjoint C (U x) - U (adjoint C x) =
      U (U.symm (adjoint C (U x))) - U (adjoint C (U.symm (U x)))
    rw [U.apply_symm_apply,U.symm_apply_apply]
  have h : ‖V‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (iso_bound U)
  rw [eq]
  apply (hs2_left V _).trans
  apply (mul_le_of_le_one_left (hs2_nonneg _) h).trans
  apply (hs2_right _ V).trans
  rw [hs2_adjoint]
  exact mul_le_of_le_one_left (hs2_nonneg _) h

theorem comm_gram (C : E d →L[ℝ] E d) (U : E d ≃ₗᵢ[ℝ] E d) :
    hs2 (comm (gram C) U.toContinuousLinearMap) ≤
      4 * ‖C‖^2 * hs2 (comm C U.toContinuousLinearMap) := by
  let V := U.toContinuousLinearMap
  let M := (C.comp V).comp (adjoint C)
  have a : (gram C).comp V - M = C.comp (comm (adjoint C) V) := by
    unfold gram M comm
    rw [comp_sub,comp_assoc,comp_assoc]
  have b : M - V.comp (gram C) = (comm C V).comp (adjoint C) := by
    unfold gram M comm
    rw [sub_comp,comp_assoc V]
  apply (hs2_difference ((gram C).comp V) M (V.comp (gram C))).trans
  rw [a,b]
  have h := (hs2_left C (comm (adjoint C) V)).trans
    (mul_le_mul_of_nonneg_left (comm_adjoint C U) (sq_nonneg _))
  have k := hs2_right (comm C V) (adjoint C)
  rw [adjoint.norm_map] at k
  unfold V at *
  linarith only [h,k]

end Strip

end BabaiDiameter.LogLog.Bridge
