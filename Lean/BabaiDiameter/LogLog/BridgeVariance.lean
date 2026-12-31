import BabaiDiameter.LogLog.BridgeTangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Scalar variance and the trace of the conditional covariance. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

theorem symmetric_exp (x : ℝ) : 2+x^2 ≤ exp x + exp (-x) := by
  have eq : (exp x + exp (-x))/2 = 1 + 2 * sinh (|x|/2)^2 := by
    rw [← cosh_eq,← cosh_abs,← mul_div_cancel₀ |x| (by norm_num : (2:ℝ)≠0)]
    conv_lhs => rw [← mul_div_assoc,mul_div_assoc,cosh_two_mul,cosh_sq']
    ring_nf
  have a : 0 ≤ |x|/2 := by positivity
  have b := pow_le_pow_left₀ a (self_le_sinh_iff.mpr a) 2
  rw [div_pow,sq_abs] at b
  linarith only [b,eq]

theorem exp_step (x : ℝ) : exp x - 1 ≤ x*exp x := by
  have b := mul_le_mul_of_nonneg_right (one_sub_le_exp_neg x) (exp_nonneg x)
  rw [← exp_add,neg_add_cancel,exp_zero] at b
  linarith only [b]

theorem variance_of_mgf {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (f : α → ℝ) (hf : MemLp f 2 μ) (A : ℝ)
    (int : ∀ t : ℝ, Integrable (fun x => exp (t*f x)) μ)
    (h : ∀ t : ℝ, (∫ x, exp (t*f x) ∂μ) ≤ exp (t^2*A/2)) :
    (∫ x, (f x)^2 ∂μ) ≤ A := by
  have approx (t : ℝ) (ht : 0 < t) :
      (∫ x, (f x)^2 ∂μ) ≤ A * exp (t^2*A/2) := by
    have le := integral_mono
      ((integrable_const (2:ℝ)).add (hf.integrable_sq.const_mul (t^2))) ((int t).add (int (-t)))
      (fun y => by simpa only [Pi.add_apply,neg_mul,mul_pow] using symmetric_exp (t*f y))
    simp only [Pi.add_apply] at le
    rw [integral_add (integrable_const _) (hf.integrable_sq.const_mul _),integral_const_mul,
      integral_const,probReal_univ,one_smul,integral_add (int t) (int (-t))] at le
    have neg := h (-t)
    rw [neg_sq] at neg
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ht)).mp
    linarith only [le,h t,neg,exp_step (t^2*A/2)]
  have hc : Continuous (fun t : ℝ => A * exp (t^2*A/2)) := by fun_prop
  have ht := tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi 0) (hc.tendsto 0)
  simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul,zero_div,exp_zero,mul_one] using
    ge_of_tendsto ht (Eventually.mono self_mem_nhdsWithin (fun t h => approx t h))

namespace Region

variable (s : Region d) {r : ℝ}

theorem centered_L2 (hr : 0 < r) (x : E d) :
    MemLp (fun y => y-s.mean r x) 2 (s.law r x) := by
  have := s.probability hr x
  exact (s.square hr x).sub (memLp_const _)

theorem covariance (hr : 0 < r) (x u : E d) :
    (∫ y, ⟪u,y-s.mean r x⟫^2 ∂s.law r x) ≤ r^2 * ‖u‖^2 := by
  have := s.probability hr x
  apply variance_of_mgf _ ((s.centered_L2 hr x).const_inner u)
  · intro t
    simpa only [real_inner_smul_left] using s.int_exp hr x (t • u) (s.mean r x)
  · intro t
    have v := s.centered_mgf hr x (t • u)
    simp only [real_inner_smul_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at v
    convert v using 2
    ring

theorem trace_bound (hr : 0 < r) (x : E d) :
    (∫ y, ‖y-s.mean r x‖^2 ∂s.law r x) ≤ d * r^2 := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  simp_rw [← e.sum_sq_inner_right]
  rw [integral_finsetSum _ (fun i _ => ((s.centered_L2 hr x).const_inner (𝕜:=ℝ) (e i)).integrable_sq)]
  refine le_trans (Finset.sum_le_sum (fun i _ => s.covariance hr x (e i))) ?_
  simp [e.norm_eq_one]

end Region

end BabaiDiameter.LogLog.Bridge
