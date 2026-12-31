import BabaiDiameter.LogLog.GaussRotateLaw

/-! The dual quadratic form has zero mixed term between the observation and the residual. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss

open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Rotation
open ContinuousLinearMap

def joint (A : Matrix I I ℂ) (a b c : ℝ) : E I × E I →L[ℝ] E I × E I :=
  (combine a b).prod (c • (b • fst ℝ (E I) (E I) - a • (op A).comp (snd ℝ (E I) (E I))))

variable {A : Matrix I I ℂ}

theorem quadratic (sa : A.IsHermitian) (x y : E I) (a b c : ℝ) :
    ⟪a • x+(c*b) • y,op A (a • x+(c*b) • y)⟫_ℝ +
      ‖b • x-(c*a) • op A y‖^2 =
    a^2*⟪x,op A x⟫_ℝ + b^2*‖x‖^2 +
      c^2*(b^2*⟪y,op A y⟫_ℝ + a^2*‖op A y‖^2) := by
  have hx : ⟪y,op A x⟫_ℝ = ⟪x,op A y⟫_ℝ := by
    rw [←selfadj sa,real_inner_comm]
  simp only [map_add,map_smul,inner_add_left,inner_add_right,norm_sub_sq_real,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,real_inner_smul_right,hx]
  ring

theorem joint_char (ps : A.PosSemidef) (a b c : ℝ)
    (L : StrongDual ℝ (E I × E I)) (x y : E I)
    (form : ∀ z t, L (z,t) = ⟪x,z⟫_ℝ + ⟪y,t⟫_ℝ) :
    charFunDual (((law A).prod (stdGaussian (E I))).map (joint A a b c)) L =
      gaussianChar (a^2*⟪x,op A x⟫_ℝ + b^2*‖x‖^2 +
        c^2*(b^2*⟪y,op A y⟫_ℝ + a^2*‖op A y‖^2)) := by
  rw [charFunDual_map,char_pair ps _ (a • x+(c*b) • y) (b • x-(c*a) • op A y)]
  · rw [quadratic ps.isHermitian]
  · intro z
    change L (a • z+b • (0:E I),c • (b • z-a • op A 0)) = _
    simp only [form,smul_zero,add_zero,map_zero,sub_zero,real_inner_smul_right,
      real_inner_smul_left,inner_add_left]
    ring
  · intro z
    change L (a • (0:E I)+b • z,c • (b • (0:E I)-a • op A z)) = _
    simp only [form,smul_zero,zero_add,zero_sub,real_inner_smul_right,
      real_inner_smul_left,inner_sub_left,inner_neg_right,selfadj ps.isHermitian]
    ring

end Rotation

end BabaiDiameter.LogLog.Gauss
