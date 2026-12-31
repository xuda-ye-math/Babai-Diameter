import BabaiDiameter.LogLog.GaussBaseDefs

/-! Realification of the matrix action, its Jacobian and the quadratic form under the square root. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss
open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

@[fun_prop] theorem continuous_applyM (A : Matrix I I ℂ) : Continuous (applyM A) :=
  A.toEuclideanLin.continuous_of_finiteDimensional

@[fun_prop] theorem continuous_ll (A : Matrix I I ℂ) : Continuous (ll A) := by
  unfold ll
  fun_prop

instance gaussian (A : Matrix I I ℂ) : IsGaussian (law A) :=
  isGaussian_map (μ := stdGaussian (E I)) ((toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt A)).restrictScalars ℝ)

theorem apply_mul (A B : Matrix I I ℂ) (z : E I) :
    applyM (A*B) z = applyM A (applyM B z) := by
  change toEuclideanCLM (𝕜 := ℂ) (A*B) z = toEuclideanCLM (𝕜 := ℂ) A (toEuclideanCLM (𝕜 := ℂ) B z)
  rw [map_mul]
  rfl

theorem apply_sub (A B : Matrix I I ℂ) (z : E I) :
    applyM (A-B) z = applyM A z - applyM B z := by
  unfold applyM
  rw [map_sub]
  rfl

theorem apply_one (z : E I) : applyM 1 z = z := by
  change toEuclideanCLM (𝕜 := ℂ) (1 : Matrix I I ℂ) z = _
  rw [map_one]
  rfl

omit [DecidableEq I] in
theorem real_part (x y : E I) : ⟪x,y⟫_ℝ = (⟪x,y⟫_ℂ).re := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Complex.re_sum]
  exact Finset.sum_congr rfl (fun _ _ => rfl)

theorem adjoint (A : Matrix I I ℂ) (x y : E I) :
    ⟪applyM A x,y⟫_ℝ = ⟪x,applyM Aᴴ y⟫_ℝ := by
  rw [real_part,real_part]
  change RCLike.re ⟪toEuclideanCLM (𝕜 := ℂ) A x,y⟫_ℂ = RCLike.re ⟪x,toEuclideanCLM (𝕜 := ℂ) (star A) y⟫_ℂ
  rw [map_star,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]

theorem sqrt_sa (A : Matrix I I ℂ) : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
  (CFC.sqrt_nonneg A).isSelfAdjoint

variable {A : Matrix I I ℂ}

theorem det_pos (pd : A.PosDef) : 0 < A.det.re := (Complex.pos_iff.mp pd.det_pos).1

theorem jacobian (pd : A.PosDef) :
    LinearMap.det ((CFC.sqrt A).toEuclideanLin.restrictScalars ℝ) = A.det.re := by
  rw [LinearMap.det_restrictScalars,toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin,
    Algebra.norm_complex_eq]
  change Complex.normSq (CFC.sqrt A).det = _
  have h : ((Complex.normSq (CFC.sqrt A).det : ℝ) : ℂ) = A.det := by
    rw [Complex.normSq_eq_conj_mul_self,← Complex.star_def,← det_conjTranspose,← det_mul,
      sqrt_sa,CFC.sqrt_mul_sqrt_self A pd.posSemidef.nonneg]
  exact congrArg Complex.re h

theorem form_sqrt (pd : A.PosDef) (z : E I) :
    ⟪applyM (CFC.sqrt A) z, applyM (1-A⁻¹) (applyM (CFC.sqrt A) z)⟫_ℝ =
      ⟪z, applyM (A-1) z⟫_ℝ := by
  have unit := (CFC.isUnit_sqrt_iff A pd.posSemidef.nonneg).mpr pd.isUnit
  have e : CFC.sqrt A * A⁻¹ * CFC.sqrt A = 1 := by
    apply unit.mul_left_cancel
    rw [← mul_assoc,← mul_assoc,CFC.sqrt_mul_sqrt_self A pd.posSemidef.nonneg,
      mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp pd.isUnit),one_mul,mul_one]
  rw [adjoint,sqrt_sa,← apply_mul,← apply_mul,mul_sub,mul_one,sub_mul,
    CFC.sqrt_mul_sqrt_self A pd.posSemidef.nonneg,e]

theorem ll_sqrt (pd : A.PosDef) (z : E I) :
    ll A (applyM (CFC.sqrt A) z) =
      (‖applyM (CFC.sqrt A) z‖^2 - ‖z‖^2)/2 - log A.det.re := by
  rw [ll,form_sqrt pd,apply_sub,apply_one,inner_sub_right,real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq (applyM _ _),adjoint,sqrt_sa,← apply_mul,
    CFC.sqrt_mul_sqrt_self A pd.posSemidef.nonneg]

end BabaiDiameter.LogLog.Gauss
