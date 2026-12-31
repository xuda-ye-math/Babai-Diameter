import BabaiDiameter.LogLog.BridgeStripProjection

/-! The same spectral cutoff gives a lower bound on the range and an upper bound on its complement. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Strip
open ContinuousLinearMap

variable {d : ℕ} {A C : E d →L[ℝ] E d}

namespace Diag
variable (q : Diag (gram C)) (θ : ℝ)

theorem gram_formula (x : E d) :
    ‖adjoint C x‖^2 = ∑ i, q.val i * ⟪q.b i,x⟫^2 := by
  rw [← real_inner_self_eq_norm_sq,adjoint_inner_left]
  change ⟪x, gram C x⟫ = _
  rw [q.inner_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem lower_range (x : E d) (hx : x ∈ LinearMap.range (q.P θ).toLinearMap) :
    θ * ‖x‖^2 ≤ ‖adjoint C x‖^2 := by
  obtain ⟨y,rfl⟩ := hx
  change θ * ‖q.P θ y‖^2 ≤ ‖adjoint C (q.P θ y)‖^2
  rw [q.gram_formula,← q.b.sum_sq_inner_right,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : θ < q.val i
  · exact mul_le_mul_of_nonneg_right h.le (sq_nonneg _)
  rw [q.P_coord,bit,ite_eq_right h]
  simp

theorem residual_square (x : E d) (tp : 0 ≤ θ) :
    ‖adjoint C (x - q.P θ x)‖^2 ≤ θ * ‖x‖^2 := by
  rw [q.gram_formula,← q.b.sum_sq_inner_right x,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [inner_sub_right,q.P_coord,bit]
  split
  · rw [one_mul,sub_self,zero_pow (by decide),mul_zero]
    exact mul_nonneg tp (sq_nonneg _)
  · next h =>
    rw [zero_mul,sub_zero]
    exact mul_le_mul_of_nonneg_right (not_lt.mp h) (sq_nonneg _)

theorem residual_norm (tp : 0 ≤ θ) : ‖C-(q.P θ).comp C‖ ≤ √θ := by
  rw [← adjoint.norm_map (C-(q.P θ).comp C),map_sub,adjoint_comp,q.P_adjoint]
  apply ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _)
  intro x
  rw [sub_apply,comp_apply,← map_sub]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt tp]
  exact q.residual_square θ x tp

end Diag

end Strip

end BabaiDiameter.LogLog.Bridge
