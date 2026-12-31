import BabaiDiameter.LogLog.GaussFlowSize

/-! Condition on the original vector to evaluate the posterior covariance term. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss

open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

variable {Λ : Type} [Fintype Λ] (μ : Law Λ) (A : Λ → Matrix I I ℂ)

namespace Flow

theorem frobenius_mean (T : Matrix I I ℂ) :
    (∫ n, ‖applyM T n‖^2 ∂stdGaussian (E I)) = 2*T.frobeniusNorm^2 := by
  simp_rw [←real_inner_self_eq_norm_sq,adjoint T,←apply_mul,standard_mean,
    frobeniusNorm_sq_eq_re_trace,RCLike.re_to_complex]

def error (p : E I × E I) := ‖applyM (bias μ A p.1) p.2‖^2

theorem error_lp (B : Matrix I I ℂ) :
    MemLp (fun p => applyM (bias μ A p.1) p.2) 2 (pair B) := by
  simp only [bias_apply]
  apply memLp_finsetSum
  intro i _
  have lp : MemLp (fun p => applyM (A i-1) p.2) 2 (pair B) :=
    (snd_lp B).continuousLinearMap_comp (Rotation.op _)
  apply lp.of_le_mul (c := 1)
    (((continuous_post_mass μ A i).comp continuous_fst).smul
      ((continuous_applyM _).comp continuous_snd)).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun p => ?_
  change ‖(posterior μ A p.1).mass i • applyM (A i-1) p.2‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (Law.mass_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right (Law.mass_le_one _ _) (norm_nonneg _)

theorem error_int (B : Matrix I I ℂ) : Integrable (error μ A) (pair B) :=
  (memLp_two_iff_integrable_sq_norm (error_lp μ A B).aestronglyMeasurable).mp
    (error_lp μ A B)

theorem error_eval (B : Matrix I I ℂ) :
    (∫ p, error μ A p ∂pair B) =
      2 * ∫ z, (bias μ A z).frobeniusNorm^2 ∂law B := by
  rw [pair,integral_prod _ (error_int μ A B)]
  unfold error
  simp only [frobenius_mean,integral_const_mul]

theorem toll_int (B : Matrix I I ℂ) (K h : ℝ) : Integrable (toll μ A K h) (pair B) :=
  (((size_int B).const_mul _).add ((error_int μ A B).const_mul _)).const_mul _

theorem toll_eval (B : Matrix I I ℂ) (K h : ℝ) :
    (∫ p, toll μ A K h p ∂pair B) =
      h*(6/K^5*(∫ p, size p ∂pair B) +
        K^15*(2 * ∫ z, (bias μ A z).frobeniusNorm^2 ∂law B)) := by
  change (∫ p, h*(6/K^5*size p+K^15*error μ A p) ∂pair B) = _
  rw [integral_const_mul,integral_add ((size_int B).const_mul _)
    ((error_int μ A B).const_mul _),integral_const_mul,integral_const_mul,error_eval]

end Flow

end BabaiDiameter.LogLog.Gauss
