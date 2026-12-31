import BabaiDiameter.LogLog.BridgeConcavity

/-! Gaussian translation on Euclidean space via a finite product of densities. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

private def single (v t : ℝ) := exp (v*t - v^2/2)

private theorem single_int (v : ℝ) : Integrable (single v) (gaussianReal 0 1) := by
  have hv : v ∈ integrableExpSet id (gaussianReal 0 1) := by
    rw [integrableExpSet_id_gaussianReal]
    trivial
  have hi : Integrable (fun t => exp (v*t)) (gaussianReal 0 1) := hv
  unfold single
  simpa only [exp_sub] using hi.div_const (exp (v^2/2))

private theorem single_mass (v : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ t in s, single v t ∂gaussianReal 0 1 = (gaussianReal v 1).real s := by
  rw [measureReal_def,gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg hs (fun x _ => gaussianPDFReal_nonneg _ _ _)),
    ← integral_indicator hs,← integral_indicator hs,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  dsimp only
  by_cases h : t ∈ s
  · rw [indicator_of_mem h,indicator_of_mem h,smul_eq_mul]
    simp only [single,gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero,mul_assoc,← exp_add]
    congr 2
    ring
  · simp [h]

private def piLaw (v : Fin d → ℝ) := Measure.pi (fun i => gaussianReal (v i) 1)

private theorem tilted_pi (v : Fin d → ℝ) :
    piLaw v = (piLaw 0).withDensity (fun t => ENNReal.ofReal (∏ i, single (v i) (t i))) := by
  unfold piLaw
  apply Measure.pi_eq
  intro s hs
  have hm := MeasurableSet.univ_pi hs
  have hi : Integrable (fun t : Fin d → ℝ => ∏ i, single (v i) (t i)) (piLaw 0) :=
    Integrable.fintype_prod (f:=fun i => single (v i)) (μ:=fun _ => gaussianReal 0 1)
      (fun i => single_int (v i))
  have pos (t : Fin d → ℝ) : 0 ≤ ∏ i, single (v i) (t i) :=
    Finset.prod_nonneg fun _ _ => exp_nonneg _
  unfold piLaw at hi
  rw [withDensity_apply _ hm,← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (ae_of_all _ pos)]
  have ne := measure_ne_top (Measure.pi fun i => gaussianReal (v i) 1) (univ.pi s)
  rw [Measure.pi_pi] at ne
  rw [← ENNReal.ofReal_toReal ne,ENNReal.toReal_prod]
  congr 1
  rw [Measure.restrict_pi_pi,integral_fintype_prod_eq_prod (f:=fun i => single (v i))]
  exact Finset.prod_congr rfl fun i _ => single_mass (v i) (hs i)

private theorem map_shift (v : Fin d → ℝ) :
    (piLaw 0).map (fun t => t + v) = piLaw v := by
  let f : Fin d → ℝ → ℝ := fun i t => t + v i
  change (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map
    (fun t i => f i (t i)) = _
  rw [Measure.pi_map_pi (f:=f) (fun _ => Measurable.aemeasurable (by unfold f; fun_prop))]
  simp only [piLaw,f,gaussianReal_map_add_const,zero_add]

open WithLp in
private theorem factor (v : E d) (t : Fin d → ℝ) :
    (∏ i, single (v i) (t i)) = exp (⟪v,toLp 2 t⟫ - ‖v‖^2/2) := by
  rw [PiLp.inner_apply,EuclideanSpace.real_norm_sq_eq,Finset.sum_div,← Finset.sum_sub_distrib,
    Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  simp [single,RCLike.inner_apply,mul_comm]

open WithLp in
theorem translate (v : E d) {f : E d → ℝ} (hf : Measurable f) :
    ∫ z, f (z+v) ∂stdGaussian (E d) =
      ∫ z, exp (⟪v,z⟫ - ‖v‖^2/2) * f z ∂stdGaussian (E d) := by
  have p : Measurable (toLp 2 : (Fin d → ℝ) → E d) := (PiLp.continuous_toLp _ _).measurable
  have eq : stdGaussian (E d) = (piLaw 0).map (toLp 2) := map_pi_eq_stdGaussian.symm
  rw [eq,integral_map p.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
    integral_map p.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  have left : (∫ t, f (toLp 2 t + v) ∂piLaw 0) = ∫ t, f (toLp 2 t) ∂piLaw v.ofLp := by
    rw [← map_shift v.ofLp,integral_map (Measurable.aemeasurable (by fun_prop))
      (Measurable.aestronglyMeasurable (show Measurable (fun t => f (toLp 2 t)) from hf.comp p))]
    simp only [WithLp.toLp_add,WithLp.toLp_ofLp]
  rw [left,tilted_pi v.ofLp,integral_withDensity_eq_integral_toReal_smul
    (by unfold single; fun_prop) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [factor,ENNReal.toReal_ofReal (exp_nonneg _),smul_eq_mul]

end BabaiDiameter.LogLog.Bridge
