import BabaiDiameter.LogLog.BridgeEnvelope

/-! Control of the inverse point as the variance changes. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

theorem sqrt_diff_bound {t : ℝ} (ht : 0 < t) (s : ℝ) :
    |√s-√t| ≤ |s-t| / √t := by
  rw [le_div_iff₀ (sqrt_pos.mpr ht)]
  by_cases hs : 0 ≤ s
  · have a : (√s-√t) * (√s+√t) = s-t := by
      rw [mul_comm,← sq_sub_sq,sq_sqrt hs,sq_sqrt ht.le]
    apply (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sqrt_nonneg s))
      (abs_nonneg (√s-√t))).trans_eq
    rw [← abs_of_nonneg (show 0 ≤ √s+√t by positivity),← abs_mul,a]
  · rw [sqrt_eq_zero_of_nonpos (not_le.mp hs).le,zero_sub,abs_neg,abs_of_nonneg (sqrt_nonneg _),
      ← sq,sq_sqrt ht.le,abs_of_neg (by linarith only [hs,ht] : s-t < 0)]
    linarith only [hs]

namespace Body
variable (K : Body d) {c ε t : ℝ}

theorem smooth_time_dist (hc : 0 < c) (x : E d) (s t : ℝ) :
    ‖K.smooth c s x-K.smooth c t x‖ ≤
      (c * |√s-√t|) * ∫ z, ‖z‖ ∂stdGaussian (E d) := by
  unfold smooth
  rw [← integral_sub (K.V_int _ _ _) (K.V_int _ _ _),← integral_const_mul]
  apply norm_integral_le_of_norm_le (IsGaussian.integrable_fun_id.norm.const_mul _)
  refine ae_of_all _ fun z => ?_
  apply (K.V_dist hc.le _ _).trans_eq
  rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs,mul_assoc]

theorem solve_variance_bound (hc : 0 < c) (he : 0 < ε) (ht : 0 < t) (x : E d) (h : ℝ) :
    ‖K.solve c ε (t+h) x-K.solve c ε t x‖ ≤
      (c * (∫ z, ‖z‖ ∂stdGaussian (E d)) / (ε * √t)) * ‖h‖ := by
  have a := K.solve_time_dist hc he x (t+h) t
  have b := K.smooth_time_dist hc (K.solve c ε t x) (t+h) t
  have k := sqrt_diff_bound ht (t+h)
  rw [add_sub_cancel_left] at k
  have p : 0 ≤ ∫ z, ‖z‖ ∂stdGaussian (E d) := integral_nonneg fun _ => norm_nonneg _
  refine (a.trans (div_le_div_of_nonneg_right b he.le)).trans ?_
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k hc.le) p) he.le).trans_eq
  rw [Real.norm_eq_abs]
  ring

end Body

end BabaiDiameter.LogLog.Bridge
