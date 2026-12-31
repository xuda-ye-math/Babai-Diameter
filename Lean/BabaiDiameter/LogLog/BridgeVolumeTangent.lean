import BabaiDiameter.LogLog.BridgeVolumeBasic

/-! A supporting line for the resolvent controls squared lengths as well as the trace. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Volume
variable {d : ℕ} {N : Scale} {ε : ℝ} {A T : E d →L[ℝ] E d}

theorem tangent (he : 0 < ε) (pos : T.IsPositive) (v : E d) (a : ℝ) :
    let x := T v + ε • v
    (a+ε)^2 * ⟪x,T v⟫ ≤ ε * ⟪x,T x⟫ + a^2 * ‖x‖^2 := by
  dsimp only
  have p := pos.inner_nonneg_right (T v - a • v)
  have q := sq_nonneg ‖T v - a • v‖
  rw [← real_inner_self_eq_norm_sq] at q ⊢
  simp only [map_sub,map_add,map_smul,inner_add_left,inner_add_right,inner_sub_left,
    inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    ← pos.inner_left_eq_inner_right v (T v), real_inner_comm (T v) v] at p q ⊢
  linear_combination ε * p + ε^2 * q

theorem response_inner (he : 0 < ε) (pos : T.IsPositive)
    (eq : ∀ x : E d, A (T x + ε • x) = (1+ε) • T x) (x : E d) (a : ℝ) :
    (a+ε)^2 * ⟪x,A x⟫ ≤ (1+ε)*(ε * ⟪x,T x⟫ + a^2 * ‖x‖^2) := by
  obtain ⟨v,h,e⟩ := response he pos eq x
  rw [e, ← h, real_inner_smul_right,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (tangent he pos v a) (by positivity)

theorem response_square (he : 0 < ε) (pos : T.IsPositive)
    (eq : ∀ x : E d, A (T x + ε • x) = (1+ε) • T x)
    (x : E d) (hx : ‖x‖ = 1) (a : ℝ) :
    (a+ε)^2 * ‖A x‖^2 ≤ (1+ε)^2 * (ε * ⟪x,T x⟫ + a^2) := by
  have h := response_inner he pos eq x a
  rw [hx,one_pow,mul_one] at h
  linear_combination (a+ε)^2 * response_norm he pos eq x + (1+ε) * h

theorem response_trace (he : 0 < ε) (pos : T.IsPositive)
    (eq : ∀ x : E d, A (T x + ε • x) = (1+ε) • T x) :
    ε * LinearMap.trace ℝ (E d) A.toLinearMap ≤
      (1+ε) * LinearMap.trace ℝ (E d) T.toLinearMap := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change ε * ⟪b i,A (b i)⟫ ≤ (1+ε)*⟪b i,T (b i)⟫
  apply le_of_mul_le_mul_left _ he
  linear_combination response_inner he pos eq (b i) 0

end Volume

end BabaiDiameter.LogLog.Bridge
