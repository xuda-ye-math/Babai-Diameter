import BabaiDiameter.LogLog.GaussBaseDensity
import BabaiDiameter.LogLog.GaussBaseMean
import BabaiDiameter.LogLog.GaussBaseQuadratic

/-! The Gaussian log likelihood has exact variance equal to the squared Frobenius distance. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss
open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

theorem hermitian_variance {T : Matrix I I ℂ} (sa : T.IsHermitian) :
    (∫ z, (⟪z,applyM T z⟫_ℝ - 2*T.trace.re)^2 ∂stdGaussian (E I)) =
      4*T.frobeniusNorm^2 := by
  let L := T.toEuclideanLin.restrictScalars ℝ
  have symm : L.IsSymmetric := by
    intro x y
    change ⟪applyM T x,y⟫_ℝ = ⟪x,applyM T y⟫_ℝ
    rw [adjoint,sa.eq]
  have h : Var[fun z => ⟪z,applyM T z⟫_ℝ; stdGaussian (E I)] =
      2 * (∫ z, ⟪z,applyM T (applyM T z)⟫_ℝ ∂stdGaussian (E I)) :=
    symmetric_variance L symm
  rw [variance_eq_integral (by fun_prop),standard_mean] at h
  simp only [← apply_mul,standard_mean] at h
  rw [h,frobeniusNorm_sq_eq_re_trace,RCLike.re_to_complex,sa.eq]
  ring

theorem variance_exact {A : Matrix I I ℂ} (pd : A.PosDef) :
    (∫ z, (ll A z - ((A-1).trace.re - Real.log A.det.re))^2 ∂law A) =
      (A-1).frobeniusNorm^2 := by
  rw [law,integral_map (by fun_prop) (by fun_prop)]
  have a : (A-1).IsHermitian := pd.isHermitian.sub isHermitian_one
  have e (z : E I) : (ll A (applyM (CFC.sqrt A) z) - ((A-1).trace.re - log A.det.re))^2 =
      (1/4:ℝ) * (⟪z,applyM (A-1) z⟫_ℝ - 2*(A-1).trace.re)^2 := by
    rw [ll,form_sqrt pd]
    ring
  simp only [e]
  rw [integral_const_mul,hermitian_variance a]
  ring

end BabaiDiameter.LogLog.Gauss
