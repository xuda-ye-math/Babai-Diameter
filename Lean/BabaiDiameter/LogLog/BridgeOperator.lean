import BabaiDiameter.LogLog.BridgeImplicit

/-! Operator bounds for the regularized map. Positivity at `c • v - T v`
provides the estimate needed for the shifted differential. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ} {c ε : ℝ} {T : E d →L[ℝ] E d}

theorem positive_square_le (hc : 0 < c) (pos : T.IsPositive) (b : ‖T‖ ≤ c) (v : E d) :
    ‖T v‖^2 ≤ c * ⟪T v,v⟫ := by
  have lim : ⟪T (T v),T v⟫ ≤ c * ‖T v‖^2 := by
    apply (real_inner_le_norm _ _).trans
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right b (norm_nonneg _))) (norm_nonneg _)
  have a := pos.inner_nonneg_left (c • v - T v)
  rw [map_sub,map_smul,inner_sub_left,real_inner_smul_left,inner_sub_right,inner_sub_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    pos.inner_left_eq_inner_right (T v) v,real_inner_self_eq_norm_sq] at a
  apply (mul_le_mul_iff_right₀ hc).mp
  linarith only [a,lim]

theorem positive_shift_ratio (hc : 0 < c) (he : 0 < ε)
    (pos : T.IsPositive) (b : ‖T‖ ≤ c) (v : E d) :
    ‖T v‖ ≤ c/(c+ε) * ‖T v + ε • v‖ := by
  by_cases z : T v = 0
  · rw [z,norm_zero]
    positivity
  have h := real_inner_le_norm (T v) (T v + ε • v)
  rw [inner_add_right,real_inner_self_eq_norm_sq,real_inner_smul_right] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < c+ε)]
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr z)).mp
  linarith only [mul_le_mul_of_nonneg_left h hc.le,
    mul_le_mul_of_nonneg_left (positive_square_le hc pos b v) he.le]

theorem ratio_small {ξ : ℝ} (he : 0 < ε) (hx : 0 ≤ ξ) (eq : c = 1+ξ) :
    (1+ε) * (c/(c+ε)) ≤ 1+ε*ξ := by
  rw [eq,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 1+ξ+ε)]
  linarith only [mul_nonneg he.le (sq_nonneg ξ),mul_nonneg (sq_nonneg ε) hx]

namespace Body
variable (K : Body d) {t : ℝ}

theorem B_derivative_ratio (hc : 0 < c) (he : 0 < ε) (ht : 0 < t) (x : E d) :
    ‖fderiv ℝ (K.B c ε t) x‖ ≤ (1+ε) * (c/(c+ε)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [K.fderiv_B hc he ht,smul_apply,ContinuousLinearMap.comp_apply,norm_smul,
    Real.norm_of_nonneg (show 0 ≤ 1+ε by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have a := positive_shift_ratio hc he (K.R_positive hc ε ht x)
    (K.R_norm hc.le ε t x) (K.A c ε t x v)
  exact a.trans_eq (by rw [← K.H_apply,K.H_A hc he ht])

theorem B_derivative_norm (he : 0 < ε) (ht : 0 < t) {ξ : ℝ} (hx : 0 ≤ ξ) (eq : c = 1+ξ)
    (x : E d) : ‖fderiv ℝ (K.B c ε t) x‖ ≤ 1+ε*ξ :=
  (K.B_derivative_ratio (by linarith only [hx,eq]) he ht x).trans (ratio_small he hx eq)

end Body

end BabaiDiameter.LogLog.Bridge
