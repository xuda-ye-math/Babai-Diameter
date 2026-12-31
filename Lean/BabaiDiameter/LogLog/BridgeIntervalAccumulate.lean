import BabaiDiameter.LogLog.BridgeIntervalNorm

/-! Tracking the orbit with relative error and accumulating deterministic Taylor remainders. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

theorem accumulate_error {n t f e x y r : ℝ} (t1 : 1 ≤ t) (f1 : 1 ≤ f)
    (ep : 0 ≤ e) (h : r ≤ x+y)
    (hx : x ≤ n*t*f*e) (hy : y ≤ t*e) : r ≤ (n+1)*(t*f)*e := by
  have k := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (zero_le_one.trans t1) f1) ep
  linarith only [h,hx,hy,k]

namespace Path
variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v w : E d} {L : List (Step G d)}

variable (p : Path N U v w L)
include p

theorem track (g : G) (near : pathFactor N L*‖U g v-v‖ ≤ N.R^2) :
    ‖(U g w-w)-applyPath L (U g v-v)‖ ≤
      (L.length:ℝ)*pathFactor N L*(exp (-N.J*N.R/100)*‖U g v-v‖) := by
  induction p with
  | nil => simp [applyPath_nil]
  | @cons w L a eqn equ tail ih =>
    have step := a.orbit_norm eqn equ g
    have t := ih (pathFactor_propagate a step near)
    have h := a.orbit_error eqn equ g (pathFactor_drop (norm_nonneg _) near)
    rw [applyPath_cons,List.length_cons,Nat.cast_add,Nat.cast_one,pathFactor_cons]
    refine accumulate_error (pathFactor_one _ _) (a.multiplier_one _)
      (mul_nonneg (exp_nonneg _) (norm_nonneg _))
      (norm_sub_le_norm_sub_add_norm_sub _ (applyPath L (U g a.next-a.next)) _) ?_ ?_
    · have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left step
        (exp_nonneg (-N.J*N.R/100))) (mul_nonneg (Nat.cast_nonneg L.length)
          (pathFactor_pos N L).le)
      exact t.trans (k.trans_eq (by ring))
    · exact (tail.lipschitz _ _).trans (mul_le_mul_of_nonneg_left h (pathFactor_pos _ _).le)

theorem taylor (h : E d) (small : pathFactor N L*‖h‖ ≤ N.R^4) :
    ‖applyPath L h - forward (L.map Step.data) h‖ ≤
      (L.length:ℝ)*(pathFactor N L)^2*(‖h‖^2*(√N.J/N.power 1149)) := by
  induction p generalizing h with
  | nil => simp [applyPath_nil,forward]
  | @cons w L a eqn equ tail ih =>
    let C := forward (L.map Step.data)
    have step := a.map_norm eqn h
    have t := ih (a.map h) (pathFactor_propagate a step small)
    have b := a.ordinary_error eqn h (pathFactor_drop (norm_nonneg _) small)
    have ep := div_nonneg (sqrt_nonneg N.J) (N.power_pos 1149).le
    rw [applyPath_cons,forward_cons,ContinuousLinearMap.comp_apply,
      List.length_cons,Nat.cast_add,Nat.cast_one,pathFactor_cons,mul_pow]
    refine accumulate_error (one_le_pow₀ (pathFactor_one _ _))
      (one_le_pow₀ (a.multiplier_one _)) (mul_nonneg (sq_nonneg _) ep)
      (norm_sub_le_norm_sub_add_norm_sub _ (C (a.map h)) _) ?_ ?_
    · have k := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) step 2) ep)
        (mul_nonneg (Nat.cast_nonneg L.length) (sq_nonneg (pathFactor N L)))
      exact t.trans (k.trans_eq (by ring))
    · change ‖C (a.map h) - C (a.data.2 h)‖ ≤ _
      rw [← map_sub]
      exact (C.le_opNorm _).trans (mul_le_mul
        (tail.derivative.trans (le_self_pow₀ (pathFactor_one _ _) (by decide : 2 ≠ 0)))
        b (norm_nonneg _) (sq_nonneg _))

end Path

end BabaiDiameter.LogLog.Bridge
