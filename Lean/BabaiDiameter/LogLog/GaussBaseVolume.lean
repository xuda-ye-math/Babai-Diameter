import BabaiDiameter.LogLog.GaussBaseDefs

/-! The standard Gaussian density on the underlying real Euclidean space. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss
open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I]

open GaussianFourier

def base (z : E I) := Real.exp (-(1/2:ℝ) * ‖z‖^2)

def total (I : Type) [Fintype I] := ∫ z : E I, base z

def pdf (z : E I) := ENNReal.ofReal ((total I)⁻¹ * base z)

theorem total_pos (I : Type) [Fintype I] : 0 < total I := by
  unfold total base
  rw [integral_rexp_neg_mul_sq_norm (by norm_num : (0:ℝ) < 1/2)]
  exact Real.rpow_pos_of_pos (by positivity) _

@[fun_prop] theorem pdf_measurable (I : Type) [Fintype I] : Measurable (pdf (I := I)) := by
  unfold pdf base
  fun_prop

private theorem pdf_finite (I : Type) [Fintype I] :
    IsFiniteMeasure ((volume : Measure (E I)).withDensity pdf) := by
  have h : Integrable (base (I := I)) := by
    by_contra h
    exact (total_pos I).ne' (integral_undef h)
  apply isFiniteMeasure_withDensity
  unfold pdf
  have nn : ∀ᵐ z : E I, 0 ≤ (total I)⁻¹ * base z := Filter.Eventually.of_forall
    fun z => mul_nonneg (inv_pos.mpr (total_pos I)).le (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal (h.const_mul _) nn]
  exact ENNReal.ofReal_ne_top

private theorem fourier (w : E I) :
    (∫ z : E I, (base z:ℂ) * Complex.exp (⟪z,w⟫_ℝ * Complex.I)) =
      (total I:ℂ) * Complex.exp (- (‖w‖:ℂ)^2 / 2) := by
  have b : 0 < (1/2:ℂ).re := by norm_num
  have e (z : E I) : (base z:ℂ) = Complex.exp (-(1/2:ℂ)*(‖z‖:ℂ)^2) := by
    unfold base
    push_cast
    rfl
  simp only [total,← integral_complex_ofReal,e,← Complex.exp_add,real_inner_comm w,
    mul_comm _ Complex.I]
  rw [integral_cexp_neg_mul_sq_norm_add b Complex.I w,integral_cexp_neg_mul_sq_norm b]
  rw [Complex.I_sq]
  congr 2
  ring

theorem std_density (I : Type) [Fintype I] :
    stdGaussian (E I) = (volume : Measure (E I)).withDensity pdf := by
  have _ := pdf_finite I
  symm
  apply Measure.ext_of_charFun
  funext w
  rw [charFun_stdGaussian,charFun_apply,integral_withDensity_eq_integral_toReal_smul
    (pdf_measurable I) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have e (z : E I) : (pdf z).toReal = (total I)⁻¹ * base z :=
    ENNReal.toReal_ofReal (mul_nonneg (inv_pos.mpr (total_pos I)).le (exp_pos _).le)
  simp only [e,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_inv,mul_assoc]
  rw [integral_const_mul,fourier,inv_mul_cancel_left₀
    (Complex.ofReal_ne_zero.mpr (total_pos _).ne')]

end BabaiDiameter.LogLog.Gauss
