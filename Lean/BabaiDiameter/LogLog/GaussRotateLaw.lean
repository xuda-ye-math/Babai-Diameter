import BabaiDiameter.LogLog.GaussRotateChar

/-! The Gaussian mixing identity. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss

open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Rotation
open ContinuousLinearMap

omit [DecidableEq I] in
def combine (a b : ℝ) : E I × E I →L[ℝ] E I :=
  a • fst ℝ (E I) (E I) + b • snd ℝ (E I) (E I)

end Rotation

open Rotation in
theorem rotate {A : Matrix I I ℂ} (pd : A.PosDef) {a b : ℝ} (eq : a^2+b^2=1) :
    (smooth A a b).PosDef ∧
      ((law A).prod (stdGaussian (E I))).map (mix a b) = law (smooth A a b) := by
  have h := smooth_pos pd eq
  let _ := law_prob A
  let _ := law_prob (smooth A a b)
  refine ⟨h,Measure.ext_of_charFunDual ?_⟩
  ext L
  obtain ⟨x,rfl⟩ := (InnerProductSpace.toDual ℝ (E I)).surjective L
  let D := InnerProductSpace.toDual ℝ (E I)
  change charFunDual (((law A).prod (stdGaussian (E I))).map (combine a b)) (D x) = _
  rw [charFunDual_map,char_law h.posSemidef,
    char_pair pd.posSemidef _ (a • x) (b • x)]
  · rw [op_smooth,map_smul,real_inner_smul_left,real_inner_smul_right,
      inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    congr 1
    ring
  · intro z
    change ⟪x,a • z+b • (0:E I)⟫_ℝ = ⟪a • x,z⟫_ℝ
    rw [smul_zero,add_zero,real_inner_smul_right,real_inner_smul_left]
  · intro z
    change ⟪x,a • (0:E I)+b • z⟫_ℝ = ⟪b • x,z⟫_ℝ
    rw [smul_zero,zero_add,real_inner_smul_right,real_inner_smul_left]

end BabaiDiameter.LogLog.Gauss
