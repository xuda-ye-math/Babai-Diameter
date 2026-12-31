import BabaiDiameter.LogLog.BridgeComplexRank

/-! On complexified real maps the squared phase error is affine in the real part of the phase. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Complexification
variable {d : ℕ}

theorem phase_entry (x y : ℝ) {ζ : ℂ} (h : ‖ζ‖ = 1) :
    ‖(x:ℂ)-ζ*(y:ℂ)‖^2 = (1+ζ.re)/2 * ‖(x:ℂ)-(y:ℂ)‖^2 +
      (1-ζ.re)/2 * ‖(x:ℂ)+(y:ℂ)‖^2 := by
  have e := Complex.sq_norm_sub_sq_re ζ
  rw [h] at e
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im]
  linarith only [congrArg (fun r : ℝ => r*y^2) e]

theorem phase_norm (A B : E d →L[ℝ] E d) {ζ : ℂ} (h : ‖ζ‖ = 1) :
    (mat A - ζ • mat B).frobeniusNorm^2 =
      (1+ζ.re)/2 * (mat A-mat B).frobeniusNorm^2 +
      (1-ζ.re)/2 * (mat A+mat B).frobeniusNorm^2 := by
  simp only [Matrix.frobeniusNorm_sq,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,
    Matrix.add_apply,entry,phase_entry _ _ h,Finset.sum_add_distrib,Finset.mul_sum]

theorem phase_lower (A B : E d →L[ℝ] E d) {ζ : ℂ} (h : ‖ζ‖ = 1) :
    min (√(hs2 (A-B))) (√(hs2 (A+B))) ≤ (mat A-ζ • mat B).frobeniusNorm := by
  have b := abs_le.mp ((Complex.abs_re_le_norm ζ).trans_eq h)
  rw [←mat_norm,←mat_norm,mat_sub,mat_add]
  let x := (mat A-mat B).frobeniusNorm
  let y := (mat A+mat B).frobeniusNorm
  have p : 0 ≤ min x y := le_min (Matrix.frobeniusNorm_nonneg _) (Matrix.frobeniusNorm_nonneg _)
  have k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p (min_le_left x y) 2)
    (by linarith only [b.1] : 0 ≤ (1+ζ.re)/2)
  have l := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p (min_le_right x y) 2)
    (by linarith only [b.2] : 0 ≤ (1-ζ.re)/2)
  apply le_of_sq_le_sq _ (Matrix.frobeniusNorm_nonneg _)
  rw [phase_norm _ _ h]
  change (min x y)^2 ≤ (1+ζ.re)/2*x^2 + (1-ζ.re)/2*y^2
  linarith only [k,l]

end Complexification

end BabaiDiameter.LogLog.Bridge
