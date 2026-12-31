import BabaiDiameter.LogLog.BridgeObserveAverage

/-! Sampling a half-smoothed positive differential realizes the desired conditional means. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Observation

variable {d : ℕ} (K : Body d) {c t : ℝ}

variable (cp : 0 < c) (cu : c ≤ 2) (tp : 0 < t)

def sensor (a : E d) : Source d where
  get z := K.D c (t/2) (a+√(t/2) • z)
  cont := (D_continuous K cp (half_pos tp)).comp (by fun_prop)
  bound _ := (K.D_norm cp.le _ _).trans cu
  pos _ := K.D_positive cp (half_pos tp) _

def offset (t : ℝ) (a y : E d) := (√(t/2))⁻¹ • (y-a)

theorem sensor_mean (a y : E d) :
    ((sensor K cp cu tp a).shift (offset t a y)).mean = K.D c t y := by
  have e (z : E d) : a+√(t/2) • (z+offset t a y) = y+√(t/2) • z := by
    rw [offset,smul_add,smul_inv_smul₀ (sqrt_pos.mpr (half_pos tp)).ne']
    abel
  simp only [Source.mean,Source.shift,sensor,e,D_semigroup K cp tp]

include tp in
theorem shift_cost (a y : E d) : ‖offset t a y‖^2/2 = ‖y-a‖^2/t := by
  rw [offset,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,sq_sqrt (half_pos tp).le]
  ring

theorem price_bound {q : ℝ} (qp : 0 < q) (a w y : E d) (n : ℕ) :
    (sensor K cp cu tp a).price (K.D c t w) q n (offset t a y) ≤
      128*q*((n:ℝ)/t * ‖y-a‖^2 + hs2 (K.D c t y - K.D c t w) +
        2*tr (K.D c t y) / n) := by
  rw [Source.price, shift_cost tp, sensor_mean K cp cu tp,← mul_div_assoc,
    div_mul_eq_mul_div]
  have v : 0 ≤ (n:ℝ) * ‖y-a‖^2 / t := by positivity
  have r : 0 ≤ tr (K.D c t y) / n := div_nonneg (K.trace_nonneg cp tp _) (Nat.cast_nonneg _)
  have k := hs2_nonneg (K.D c t y-K.D c t w)
  rw [mul_div_assoc (4*q),mul_div_assoc (2:ℝ) (tr (K.D c t y))]
  linarith only [mul_nonneg qp.le v,mul_nonneg qp.le r,mul_nonneg qp.le k]

end Observation

end BabaiDiameter.LogLog.Bridge
