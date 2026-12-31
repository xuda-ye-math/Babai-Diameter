import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Fourth moments of a standard real normal from the moment generating function. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss
open Real ProbabilityTheory MeasureTheory

private theorem exp_deriv (t : ℝ) :
    HasDerivAt (fun x : ℝ => exp (x^2/2)) (t * exp (t^2/2)) t := by
  refine (((hasDerivAt_id' t).fun_pow 2).div_const 2).exp.congr_deriv ?_
  norm_num
  ring

private theorem fourth_deriv :
    iteratedDeriv 4 (fun x : ℝ => exp (x^2/2)) 0 = 3 := by
  let g (x : ℝ) := exp (x^2/2)
  have first : deriv g = (fun x => x*g x) := funext fun x => (exp_deriv x).deriv
  have second : deriv (fun x => x*g x) = (fun x => (1+x^2)*g x) := by
    funext t
    refine (((hasDerivAt_id' t).fun_mul (exp_deriv t)).congr_deriv ?_).deriv
    unfold g
    ring
  have third : deriv (fun x => (1+x^2)*g x) = (fun x => (3*x+x^3)*g x) := by
    funext t
    refine ((((hasDerivAt_id' t).fun_pow 2).const_add 1).fun_mul (exp_deriv t)).deriv.trans ?_
    unfold g
    norm_num
    ring
  change iteratedDeriv 4 g 0 = 3
  rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_succ,
    iteratedDeriv_zero]
  rw [first,second,third]
  have a := hasDerivAt_id' (0:ℝ)
  rw [(((a.const_mul 3).fun_add (a.fun_pow 3)).fun_mul (exp_deriv 0)).deriv]
  norm_num

theorem fourth_standard :
    (∫ x : ℝ, x^4 ∂gaussianReal 0 1) = 3 := by
  have h : 0 ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
    rw [integrableExpSet_id_gaussianReal,interior_univ]
    exact Set.mem_univ _
  have e := iteratedDeriv_mgf_zero h 4
  rw [mgf_id_gaussianReal] at e
  simp only [zero_mul,zero_add,NNReal.coe_one,one_mul,Pi.pow_apply,id_eq] at e
  exact e.symm.trans fourth_deriv

theorem second_standard :
    (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 := by
  have h : MemLp id 2 (gaussianReal 0 1) := IsGaussian.memLp_two_id
  have e := variance_eq_sub h
  simp only [variance_id_gaussianReal,Pi.pow_apply,id_eq,integral_id_gaussianReal] at e
  norm_num at e
  exact e.symm

theorem square_mem : MemLp (fun x : ℝ => x^2) 2 (gaussianReal 0 1) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  simp only [← pow_mul]
  by_contra h
  exact (by norm_num : (3:ℝ) ≠ 0) (fourth_standard.symm.trans (integral_undef h))

theorem square_variance :
    Var[fun x : ℝ => x^2; gaussianReal 0 1] = 2 := by
  rw [variance_eq_sub square_mem]
  simp only [Pi.pow_apply,← pow_mul,show (2:ℕ)*2 = 4 from rfl,fourth_standard,second_standard]
  norm_num

end BabaiDiameter.LogLog.Gauss
