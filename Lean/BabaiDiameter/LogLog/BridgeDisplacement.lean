import BabaiDiameter.LogLog.BridgeSpread

/-! Centered trace identity and displacement control for the trace
integrand. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

theorem sqrt_weight {W : E d → ℝ} (hw : ∀ z, 0 ≤ W z)
    (hi : Integrable W (stdGaussian (E d))) {J : ℝ} (hj : log 2 ≤ J)
    (h : (∫ z, W z ∂stdGaussian (E d)) ≤ 4*J) :
    Integrable (fun z => √(W z)) (stdGaussian (E d)) ∧
      (∫ z, √(W z) ∂stdGaussian (E d)) ≤ 2*√J := by
  have i : Integrable (fun z => √(W z)) (stdGaussian (E d)) := by
    apply (hi.add (integrable_const (1:ℝ))).mono'
      (continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable)
    refine ae_of_all _ fun z => ?_
    change ‖√(W z)‖ ≤ W z + 1
    rw [Real.norm_of_nonneg (sqrt_nonneg _)]
    linarith only [sq_nonneg (√(W z)-1),sq_sqrt (hw z),hw z]
  have jp := (log_pos (show (1:ℝ) < 2 by norm_num)).trans_le hj
  have a (z : E d) : 4*√J*√(W z) ≤ W z+4*J := by
    linarith only [sq_nonneg (√(W z)-2*√J),sq_sqrt (hw z),sq_sqrt jp.le]
  have b := integral_mono (i.const_mul (4*√J)) (hi.add (integrable_const (4*J))) a
  simp only [Pi.add_apply] at b
  rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul,integral_const_mul]
    at b
  refine ⟨i,?_⟩
  apply (mul_le_mul_iff_right₀ (sqrt_pos.mpr jp)).mp
  linarith only [b,h,sq_sqrt jp.le]

namespace Body

variable (K : Body d) {t c ξ ρ : ℝ} {p : E d}

theorem centered_trace (c : ℝ) (ht : 0 < t) (p y : E d) :
    LinearMap.trace ℝ (E d) (K.D c t y).toLinearMap =
      (√t)⁻¹ * ∫ z, ⟪z,K.V c (y+√t • z)-p⟫ ∂stdGaussian (E d) := by
  have i : Integrable (fun z => ⟪z,K.V c (y+√t • z)⟫) (stdGaussian (E d)) :=
    int_inner IsGaussian.memLp_two_id (K.V_L2 c (affine_L2 y √t))
  have j : Integrable (fun z => ⟪z,p⟫) (stdGaussian (E d)) :=
    IsGaussian.integrable_fun_id.inner_const p
  rw [K.D_trace c ht y]
  simp_rw [inner_sub_right,integral_sub i j,real_inner_comm p,integral_inner
    IsGaussian.integrable_fun_id,integral_id_stdGaussian,inner_zero_right,sub_zero]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun z => real_inner_comm _ _)

theorem trace_integrand (hp : p ∈ K.carrier) (hr : 0 ≤ ρ) (hx : 0 < ξ)
    (x1 : ξ ≤ 1) (hc : c = 1+ξ) (ht : 0 < t) {W : E d → ℝ} (hw : ∀ z, 0 ≤ W z)
    (control : ∀ x ∈ K.carrier, let h := x-p; let q := -2*⟪p,h⟫
      ‖h‖^2 ≤ q ∧ ∀ z, |⟪z,h⟫| ≤ 2*√(W z)*(√q+4*ρ)) (y z : E d) :
    ⟪z,K.V c (y+√t • z)-p⟫ ≤
      (10*ρ + 8*‖y-p‖/ξ) * √(W z) + (80*√t/ξ) * W z := by
  obtain ⟨_,a,b⟩ := K.spread hp hr hx hc ht hw control y z
  apply ((le_abs_self _).trans a).trans
  have k : 2*c/ξ ≤ 4/ξ := div_le_div_of_nonneg_right (by linarith only [hc,x1]) hx.le
  have m := b.trans (add_le_add_right (mul_le_mul_of_nonneg_right k
    (show 0 ≤ ‖y-p‖ + 10*√(t*W z) by positivity)) _)
  apply (mul_le_mul_of_nonneg_left (add_le_add_left m (4*ρ))
    (show 0 ≤ 2*√(W z) by positivity)).trans_eq
  rw [sqrt_mul ht.le]
  field_simp
  linarith only [congrArg (fun s => √t*s) (sq_sqrt (hw z))]

end Body

end BabaiDiameter.LogLog.Bridge
