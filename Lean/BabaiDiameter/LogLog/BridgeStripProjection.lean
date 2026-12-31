import BabaiDiameter.LogLog.BridgeStripReverse

/-! Orthogonal projection onto the coordinates above a threshold. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Strip
open ContinuousLinearMap

variable {d : ℕ} {A C : E d →L[ℝ] E d}

namespace Diag
variable (q : Diag A) (θ : ℝ)

def bit (i : Fin d) : ℝ := if θ < q.val i then 1 else 0

def above : Finset (Fin d) := Finset.univ.filter (fun i => θ < q.val i)

def P : E d →L[ℝ] E d :=
  (q.b.toBasis.constr ℝ (fun i => q.bit θ i • q.b i)).toContinuousLinearMap

theorem P_apply (i : Fin d) : q.P θ (q.b i) = q.bit θ i • q.b i :=
  q.b.toBasis.constr_basis ℝ (fun j => q.bit θ j • q.b j) i

def projected : Diag (q.P θ) := ⟨q.b,q.bit θ,q.P_apply θ⟩

theorem P_adjoint : adjoint (q.P θ) = q.P θ := (q.projected θ).selfadjoint

theorem P_coord (i : Fin d) (x : E d) :
    ⟪q.b i,q.P θ x⟫ = q.bit θ i * ⟪q.b i,x⟫ := (q.projected θ).coord i x

theorem P_idem : (q.P θ).comp (q.P θ) = q.P θ := by
  apply ContinuousLinearMap.coe_injective
  apply q.b.toBasis.ext
  intro i
  change q.P θ (q.P θ (q.b i)) = q.P θ (q.b i)
  rw [q.P_apply,map_smul,q.P_apply]
  unfold bit
  split <;> simp

theorem P_rank :
    (Module.finrank ℝ (LinearMap.range (q.P θ).toLinearMap) : ℝ) = (q.above θ).card := by
  have idem : IsIdempotentElem (q.P θ).toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap (q.P_idem θ)
  rw [← (LinearMap.IsIdempotentElem.isProj_range _ idem).trace, (q.projected θ).trace]
  change ∑ i, q.bit θ i = _
  simp only [bit, above, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem P_contract (x : E d) : ‖q.P θ x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← q.b.sum_sq_inner_right, ← q.b.sum_sq_inner_right x]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [q.P_coord,bit]
  split
  · rw [one_mul]
  · rw [zero_mul,zero_pow (by decide)]
    exact sq_nonneg _

theorem residual_contract (x : E d) : ‖x-q.P θ x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← q.b.sum_sq_inner_right, ← q.b.sum_sq_inner_right x]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [inner_sub_right,q.P_coord,bit]
  split
  · rw [one_mul,sub_self,zero_pow (by decide)]
    exact sq_nonneg _
  · rw [zero_mul,sub_zero]

end Diag

end Strip

end BabaiDiameter.LogLog.Bridge
