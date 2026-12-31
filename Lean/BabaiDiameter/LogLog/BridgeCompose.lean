import BabaiDiameter.LogLog.BridgeOperator

/-! Left and right composition estimates for the squared
Hilbert–Schmidt norm. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

theorem hs2_adjoint (T : E d →L[ℝ] E d) : hs2 (ContinuousLinearMap.adjoint T) = hs2 T := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have eq (U : E d →L[ℝ] E d) : hs2 U = ∑ i, ‖U (e i)‖^2 := by
    simp only [hs2,e,EuclideanSpace.basisFun_apply]
  rw [eq,eq]
  conv_lhs =>
    enter [2,i]
    rw [← e.sum_sq_inner_left]
  simp_rw [ContinuousLinearMap.adjoint_inner_left]
  rw [Finset.sum_comm]
  simp_rw [e.sum_sq_inner_right]

theorem hs2_left (P T : E d →L[ℝ] E d) :
    hs2 (P.comp T) ≤ ‖P‖^2 * hs2 T := by
  unfold hs2
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ContinuousLinearMap.comp_apply,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (P.le_opNorm _) 2

theorem hs2_right (T Q : E d →L[ℝ] E d) :
    hs2 (T.comp Q) ≤ ‖Q‖^2 * hs2 T := by
  rw [← hs2_adjoint (T.comp Q),ContinuousLinearMap.adjoint_comp]
  exact (hs2_left _ _).trans_eq (by rw [hs2_adjoint,ContinuousLinearMap.adjoint.norm_map])

theorem hs2_both {P Q : E d →L[ℝ] E d} {a b : ℝ} (p : ‖P‖ ≤ a) (q : ‖Q‖ ≤ b)
    (s : ℝ) (T : E d →L[ℝ] E d) :
    hs2 (s • P.comp (T.comp Q)) ≤ (s*a*b)^2 * hs2 T := by
  have i := (hs2_left P (T.comp Q)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) p 2) (hs2_nonneg _))
  have j := (hs2_right T Q).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) q 2) (hs2_nonneg _))
  rw [hs2_smul,mul_pow,mul_pow,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (i.trans (mul_le_mul_of_nonneg_left j (sq_nonneg _))) (sq_nonneg _)

end BabaiDiameter.LogLog.Bridge
