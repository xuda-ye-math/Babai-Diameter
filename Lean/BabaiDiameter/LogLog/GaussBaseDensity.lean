import BabaiDiameter.LogLog.GaussBaseApply
import BabaiDiameter.LogLog.GaussBaseVolume

/-! The likelihood ratio follows by change of variables through the positive square root. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss
open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

variable {A : Matrix I I ℂ}

private theorem map_volume (pd : A.PosDef) :
    (volume : Measure (E I)).map (applyM (CFC.sqrt A)) = ENNReal.ofReal A.det.re⁻¹ • volume := by
  let L := (CFC.sqrt A).toEuclideanLin.restrictScalars ℝ
  have e : LinearMap.det L = A.det.re := jacobian pd
  have nz : LinearMap.det L ≠ 0 := e.symm ▸ (det_pos pd).ne'
  change volume.map L = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume nz,e,
    abs_of_pos (inv_pos.mpr (det_pos pd))]

private theorem change (pd : A.PosDef) (x : E I) :
    ENNReal.ofReal A.det.re *
      (pdf (applyM (CFC.sqrt A) x) *
        ENNReal.ofReal (Real.exp (ll A (applyM (CFC.sqrt A) x)))) = pdf x := by
  have pp := det_pos pd
  have norm := (inv_pos.mpr (total_pos I)).le
  unfold pdf base
  rw [← ENNReal.ofReal_mul (mul_nonneg norm (exp_pos _).le),
    ← ENNReal.ofReal_mul pp.le,ll_sqrt pd]
  apply congrArg ENNReal.ofReal
  rw [mul_assoc _ (Real.exp _),← exp_add,
    show -(1/2:ℝ)*‖applyM (CFC.sqrt A) x‖^2 +
      ((‖applyM (CFC.sqrt A) x‖^2 - ‖x‖^2)/2 - log A.det.re) =
      -(1/2:ℝ)*‖x‖^2-log A.det.re by ring,exp_sub,exp_log pp]
  field_simp

theorem density (pd : A.PosDef) :
    law A = (stdGaussian (E I)).withDensity (fun z => ENNReal.ofReal (Real.exp (ll A z))) := by
  let f := applyM (CFC.sqrt A)
  let t (z : E I) := ENNReal.ofReal (Real.exp (ll A z))
  let g (z : E I) := ENNReal.ofReal A.det.re * (pdf z * t z)
  have mf : Measurable f := (continuous_applyM _).measurable
  have mt : Measurable t := by unfold t; fun_prop
  have mg : Measurable g := by unfold g; fun_prop
  have e : (pdf (I := I)) = g ∘ f := funext fun z => (change pd z).symm
  have trans : (volume.withDensity pdf).map f = (volume.map f).withDensity g := by
    ext1 s hs
    rw [Measure.map_apply mf hs,withDensity_apply _ (mf hs),withDensity_apply _ hs,
      setLIntegral_map hs mg mf,e]
    rfl
  rw [law,std_density,← withDensity_mul _ (pdf_measurable I) mt]
  change (volume.withDensity pdf).map f = volume.withDensity (pdf * t)
  rw [trans,map_volume pd,withDensity_smul_measure]
  have dg : g = ENNReal.ofReal A.det.re • (pdf * t) := rfl
  rw [dg,withDensity_smul _ ((pdf_measurable I).mul mt),smul_smul,
    ← ENNReal.ofReal_mul (inv_pos.mpr (det_pos pd)).le,inv_mul_cancel₀ (det_pos pd).ne',
    ENNReal.ofReal_one,one_smul]

end BabaiDiameter.LogLog.Gauss
