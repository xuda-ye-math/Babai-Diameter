import BabaiDiameter.LogLog.Bridge

/-! The standard Gaussian density and its logarithmic ratio under dilation. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

private theorem volume_density_pi :
    (Measure.pi fun _ : Fin d => gaussianReal 0 1) =
      (volume : Measure (Fin d → ℝ)).withDensity
        (fun t => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (t i))) := by
  apply Measure.pi_eq
  intro s hs
  have hi : Integrable (fun t : Fin d → ℝ => ∏ i, gaussianPDFReal 0 1 (t i)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f:=fun _ => gaussianPDFReal 0 1)
      (μ:=fun _ => volume) (fun _ => integrable_gaussianPDFReal 0 1)
  have pos (t : Fin d → ℝ) : 0 ≤ ∏ i, gaussianPDFReal 0 1 (t i) :=
    Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),← ofReal_integral_eq_lintegral_ofReal
    hi.integrableOn (ae_of_all _ pos)]
  have ne := measure_ne_top (Measure.pi fun _ => gaussianReal 0 1) (univ.pi s)
  rw [Measure.pi_pi] at ne
  rw [← ENNReal.ofReal_toReal ne,ENNReal.toReal_prod]
  congr 1
  rw [volume_pi,Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (f:=fun _ => gaussianPDFReal 0 1)]
  apply Finset.prod_congr rfl
  intro i _
  rw [gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg (hs i) (fun _ _ => gaussianPDFReal_nonneg _ _ _))]

def density (x : E d) := (√(2*π))⁻¹ ^ d * exp (-(‖x‖^2)/2)

theorem density_positive (x : E d) : 0 < density x := by unfold density; positivity

open WithLp in
private theorem density_product (t : Fin d → ℝ) :
    ∏ i, gaussianPDFReal 0 1 (t i) = density (toLp 2 t) := by
  simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_sum,density,
    EuclideanSpace.real_norm_sq_eq,← Finset.sum_div,Finset.sum_neg_distrib]

open WithLp in
theorem standard_density {f : E d → ℝ} (hf : Measurable f) :
    (∫ z, f z ∂stdGaussian (E d)) = ∫ z, density z * f z := by
  have h := PiLp.volume_preserving_toLp (Fin d)
  rw [← map_pi_eq_stdGaussian,integral_map h.measurable.aemeasurable hf.aestronglyMeasurable,
    volume_density_pi,integral_withDensity_eq_integral_toReal_smul
      (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [density_product,ENNReal.toReal_ofReal (density_positive _).le,smul_eq_mul]
  exact h.integral_comp (MeasurableEquiv.toLp 2 _).measurableEmbedding
    (fun z => density z * f z)

theorem translated_density {f : E d → ℝ} (hf : Measurable f) (u : E d) :
    (∫ z, f z ∂free 1 u) = ∫ z, density (z-u) * f z := by
  rw [free_integral hf,standard_density (by fun_prop),
    ← integral_add_left_eq_self (μ:=volume) (fun z => density (z-u) * f z) u]
  simp only [one_smul,add_sub_cancel_left]

def logRatio (h : ℝ) (u z : E d) : ℝ :=
  d*h + (‖z-u‖^2 - ‖exp h • z-u‖^2)/2

theorem density_ratio (h : ℝ) (u z : E d) :
    density (z-u) * exp (logRatio h u z) = exp h ^ d * density (exp h • z-u) := by
  unfold density logRatio
  rw [← Real.exp_nat_mul,mul_assoc,mul_left_comm (exp _),← Real.exp_add,← Real.exp_add]
  congr 2
  ring

theorem dilated_density {f : E d → ℝ} (hf : Measurable f) (u : E d) (h : ℝ) :
    (∫ z, f z ∂free 1 u) =
      ∫ z, exp (logRatio h u z) * f (exp h • z) ∂free 1 u := by
  rw [translated_density hf,translated_density (by unfold logRatio; fun_prop)]
  simp_rw [← mul_assoc,density_ratio,mul_assoc]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg
    (f:=fun z => density (z-u) * f z) volume _ (hR:=exp_nonneg h)]
  simp [E,smul_eq_mul,(pow_pos (exp_pos h) d).ne']

end BabaiDiameter.LogLog.Bridge
