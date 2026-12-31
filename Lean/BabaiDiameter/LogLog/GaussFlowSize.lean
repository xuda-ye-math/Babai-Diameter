import BabaiDiameter.LogLog.GaussFlowCoupling

/-! Second moments of the original Gaussian pair and their uniform bound. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss

open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

variable {Λ : Type} [Fintype Λ] (μ : Law Λ) (A : Λ → Matrix I I ℂ)

namespace Flow

theorem size_int (B : Matrix I I ℂ) : Integrable size (pair B) :=
  ((memLp_two_iff_integrable_sq_norm (fst_lp B).aestronglyMeasurable).mp (fst_lp B)).add
    ((memLp_two_iff_integrable_sq_norm (snd_lp B).aestronglyMeasurable).mp (snd_lp B))

theorem size_eval {B : Matrix I I ℂ} (pd : B.PosDef) :
    (∫ p, size p ∂pair B) = 2*B.trace.re + 2*Fintype.card I := by
  have l : (∫ z, ‖z‖^2 ∂law B) = 2*B.trace.re := by
    simpa only [apply_one,real_inner_self_eq_norm_sq,Matrix.one_mul] using mean pd 1
  have r : (∫ z : E I, ‖z‖^2 ∂stdGaussian (E I)) = 2*Fintype.card I := by
    simpa only [apply_one,real_inner_self_eq_norm_sq,trace_one,Complex.natCast_re] using
      standard_mean (1:Matrix I I ℂ)
  unfold size
  rw [integral_add
    ((memLp_two_iff_integrable_sq_norm (fst_lp B).aestronglyMeasurable).mp (fst_lp B))
    ((memLp_two_iff_integrable_sq_norm (snd_lp B).aestronglyMeasurable).mp (snd_lp B))]
  unfold pair
  rw [integral_fun_fst (fun z : E I => ‖z‖^2),integral_fun_snd (fun z : E I => ‖z‖^2),
    probReal_univ,probReal_univ,one_smul,one_smul,l,r]

namespace Setup
variable {A : Λ → Matrix I I ℂ} {K : ℝ} (s : Setup A K)
include s
omit [Fintype Λ] in
theorem size_bound (i : Λ) :
    (∫ p, size p ∂pair (A i)) ≤ K^2 * Fintype.card I := by
  have tr := (PosSemidef.one).re_trace_mul_le_of_le_smul_one (s.hi i)
  rw [RCLike.re_to_complex,RCLike.re_to_complex,Matrix.one_mul,trace_one,
    Complex.natCast_re] at tr
  rw [size_eval (s.pd i)]
  have q : 2*(1000*K) + 2 ≤ K^2 := by
    linarith only [s.Kbig,mul_le_mul_of_nonneg_right s.Kbig s.Kp.le]
  linarith only [mul_le_mul_of_nonneg_right q (Nat.cast_nonneg (Fintype.card I) : (0:ℝ) ≤ _),tr]

end Setup
end Flow

end BabaiDiameter.LogLog.Gauss
