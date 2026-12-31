import BabaiDiameter.LogLog.BridgeCompose

/-! Resolvent comparison for two local maps and the spatial
Hilbert–Schmidt Lipschitz estimate. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Body

variable {d : ℕ} (K : Body d) {c ε t : ℝ}

theorem resolvent_difference (P : Body d) (hc : 0 < c) (he : 0 < ε) (ht : 0 < t)
    (x y v : E d) :
    K.A c ε t x ((K.R c ε t x-P.R c ε t y) (P.A c ε t y v)) =
      P.A c ε t y v - K.A c ε t x v := by
  have diff (u : E d) : (K.R c ε t x-P.R c ε t y) u = K.H c ε t x u-P.H c ε t y u := by
    rw [K.H_apply,P.H_apply,add_sub_add_right_eq_sub,sub_apply]
  rw [diff,map_sub,K.A_H hc he ht,P.H_A hc he ht]

theorem B_derivative_difference (P : Body d) (hc : 0 < c) (he : 0 < ε) (ht : 0 < t)
    (x y : E d) :
    fderiv ℝ (K.B c ε t) x - fderiv ℝ (P.B c ε t) y =
      ((1+ε)*ε) • (K.A c ε t x).comp ((K.R c ε t x-P.R c ε t y).comp (P.A c ε t y)) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [sub_apply,K.fderiv_B_apply hc he ht,P.fderiv_B_apply hc he ht,
    smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    K.resolvent_difference P hc he ht]
  module

theorem B_derivative_compare (P : Body d) (hc : 0 < c) (he : 0 < ε) (ht : 0 < t)
    (x y : E d) :
    hs2 (fderiv ℝ (K.B c ε t) x - fderiv ℝ (P.B c ε t) y) ≤
      ((1+ε)/ε)^2 * hs2 (K.R c ε t x-P.R c ε t y) := by
  rw [K.B_derivative_difference P hc he ht]
  apply (hs2_both (K.A_norm hc he ht x) (P.A_norm hc he ht y) _ _).trans_eq
  rw [show (1+ε)*ε*ε⁻¹*ε⁻¹ = (1+ε)/ε by field_simp]

theorem R_dist (hc : 0 < c) (he : 0 < ε) (ht : 0 < t) (x y : E d) :
    hs2 (K.R c ε t x-K.R c ε t y) ≤ c^2 * ((1+ε)/ε * ‖x-y‖)^2 / t := by
  unfold R
  apply (K.D_dist hc.le ht _ _).trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (K.solve_dist hc he t x y) 2) (sq_nonneg _)) ht.le

theorem B_derivative_dist (hc : 0 < c) (he : 0 < ε) (ht : 0 < t)
    (e1 : ε ≤ 1) (x y : E d) :
    hs2 (fderiv ℝ (K.B c ε t) x - fderiv ℝ (K.B c ε t) y) ≤
      (4*c/ε^2)^2 * ‖x-y‖^2 / t := by
  have b : (1+ε)/ε ≤ 2/ε := div_le_div_of_nonneg_right (by linarith only [e1]) he.le
  have a := (K.B_derivative_compare K hc he ht x y).trans
    (mul_le_mul (pow_le_pow_left₀ (by positivity) b 2) (K.R_dist hc he ht x y)
      (hs2_nonneg _) (sq_nonneg _))
  refine a.trans ?_
  have eq : (4*c/ε^2)^2 * ‖x-y‖^2 / t =
      (2/ε)^2 * (c^2 * (2/ε * ‖x-y‖)^2 / t) := by ring
  rw [eq]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right b (norm_nonneg _)) 2)
    (sq_nonneg _)) ht.le) (sq_nonneg _)

end Body

end BabaiDiameter.LogLog.Bridge
