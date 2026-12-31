import BabaiDiameter.LogLog.BridgeProxyBasic

/-! A one-dimensional quadratic Gaussian moment by convex interpolation. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Proxy

def scalarMoment (r : ℝ) := ∫ x, exp (r*x^2/64) ∂gaussianReal 0 1

theorem quarter_integrable :
    Integrable (fun x => exp (x^2/4)) (gaussianReal 0 1) := by
  by_contra ni
  exact (sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
    (exp_quarter_square.symm.trans (integral_undef ni))

theorem scalar_int {r : ℝ} (b : r ≤ 16) :
    Integrable (fun x => exp (r*x^2/64)) (gaussianReal 0 1) := by
  apply quarter_integrable.mono' (by fun_prop)
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_of_nonneg (exp_nonneg _),exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg x)]

theorem scalar_lower {r : ℝ} (p : 0 ≤ r) (b : r ≤ 16) : 1 ≤ scalarMoment r := by
  have h := integral_mono (μ:=gaussianReal 0 1) (integrable_const (1:ℝ))
    (scalar_int b) (fun x => one_le_exp (by positivity : 0 ≤ r*x^2/64))
  simpa only [integral_const,probReal_univ,one_smul,scalarMoment] using h

theorem scalar_bound {r : ℝ} (p : 0 ≤ r) (b : r ≤ 16) : scalarMoment r ≤ exp (r/32) := by
  let w := r/16
  have wp : 0 ≤ w := by unfold w; positivity
  have w1 : w ≤ 1 := by unfold w; linarith only [b]
  have mix (x : ℝ) : exp (r*x^2/64) ≤ (1-w)+w*exp (x^2/4) := by
    have h := convexOn_exp.2 (mem_univ 0) (mem_univ (x^2/4))
      (sub_nonneg.mpr w1) wp (sub_add_cancel _ _)
    simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at h
    rw [show r*x^2/64 = w*(x^2/4) by unfold w; ring]
    exact h
  have k := integral_mono (scalar_int b)
    ((integrable_const (1-w)).add (quarter_integrable.const_mul w)) (fun x => mix x)
  simp only [Pi.add_apply] at k
  rw [integral_add (integrable_const _) (quarter_integrable.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,exp_quarter_square] at k
  have sq : √2 ≤ 3/2 := sqrt_le_iff.mpr (by norm_num)
  apply k.trans
  apply le_trans _ (add_one_le_exp _)
  unfold w at *
  linarith only [mul_le_mul_of_nonneg_left sq p]

end Proxy

end BabaiDiameter.LogLog.Bridge
