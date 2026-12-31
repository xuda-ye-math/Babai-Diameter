import BabaiDiameter.LogLog.GaussRotateJoint

/-! A reflection of the residual at fixed observation, and the resulting regression identity. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss

open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Rotation
open ContinuousLinearMap

theorem reflection {A : Matrix I I ℂ} (ps : A.PosSemidef) (a b : ℝ) :
    ((law A).prod (stdGaussian (E I))).map (joint A a b 1) =
      ((law A).prod (stdGaussian (E I))).map (joint A a b (-1)) := by
  let _ := law_prob A
  apply Measure.ext_of_charFunDual
  ext L
  let D := InnerProductSpace.toDual ℝ (E I)
  obtain ⟨x,hx⟩ := D.surjective (L.comp (inl ℝ (E I) (E I)))
  obtain ⟨y,hy⟩ := D.surjective (L.comp (inr ℝ (E I) (E I)))
  have form (z t : E I) : L (z,t) = ⟪x,z⟫_ℝ + ⟪y,t⟫_ℝ := by
    change L (z,t) = D x z+D y t
    rw [hx,hy,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,←map_add,inl_apply,inr_apply]
    simp
  rw [joint_char ps _ _ _ L x y form,joint_char ps _ _ _ L x y form,neg_sq]

end Rotation

open Rotation in
theorem regression {A : Matrix I I ℂ} (pd : A.PosDef) {a b : ℝ} (eq : a^2+b^2=1)
    (f : E I → E I) (fm : Measurable f) (fl : MemLp f 2 (law (smooth A a b))) :
    (∫ z : E I × E I, ⟪f (mix a b z), b • z.1 - a • applyM A z.2⟫_ℝ
      ∂((law A).prod (stdGaussian (E I)))) = 0 := by
  let μ := (law A).prod (stdGaussian (E I))
  let F := fun z : E I × E I => ⟪f z.1,z.2⟫_ℝ
  have obs (c : ℝ) : MemLp (f ∘ Prod.fst) 2 (μ.map (joint A a b c)) := by
    apply (memLp_map_measure_iff fm.aestronglyMeasurable measurable_fst.aemeasurable).mp
    rw [Measure.map_map measurable_fst (joint A a b c).measurable]
    change MemLp f 2 (μ.map (mix a b))
    rw [show μ.map (mix a b) = law (smooth A a b) from (rotate pd eq).2]
    exact fl
  have pair (c : ℝ) :
      (∫ z, F z ∂μ.map (joint A a b c)) =
      ∫ z, ⟪f (mix a b z), c • (b • z.1-a • applyM A z.2)⟫_ℝ ∂μ :=
    integral_map (joint A a b c).measurable.aemeasurable
      ((obs c).aestronglyMeasurable.inner measurable_snd.aestronglyMeasurable)
  have h := pair 1
  rw [show μ.map (joint A a b 1) = μ.map (joint A a b (-1)) from
    reflection pd.posSemidef a b,pair] at h
  simp only [one_smul,neg_one_smul,inner_neg_right,integral_neg] at h
  change (∫ z, ⟪f (mix a b z), b • z.1-a • applyM A z.2⟫_ℝ ∂μ) = 0
  linarith only [h]

end BabaiDiameter.LogLog.Gauss
