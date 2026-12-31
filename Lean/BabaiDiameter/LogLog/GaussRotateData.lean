import BabaiDiameter.LogLog.GaussBaseDefs

/-! Real-linear Gaussian mixing on complex Euclidean space. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss

open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

def smooth (A : Matrix I I ℂ) (a b : ℝ) := a^2 • A + b^2 • (1 : Matrix I I ℂ)

omit [DecidableEq I] in
def mix (a b : ℝ) (z : E I × E I) := a • z.1 + b • z.2

namespace Rotation
variable {A : Matrix I I ℂ}

omit [Fintype I] in
theorem smooth_pos (pd : A.PosDef) {a b : ℝ} (eq : a^2+b^2=1) :
    (smooth A a b).PosDef := by
  unfold smooth
  by_cases h : a = 0
  · rw [h,zero_pow (by decide),zero_add] at eq
    rw [h,zero_pow (by decide),eq,zero_smul,one_smul,zero_add]
    exact PosDef.one
  exact (pd.smul (sq_pos_of_ne_zero h)).add_posSemidef
    (PosSemidef.one.smul (sq_nonneg b))

def op (A : Matrix I I ℂ) : E I →L[ℝ] E I :=
  A.toEuclideanLin.toContinuousLinearMap.restrictScalars ℝ

omit [DecidableEq I] in
theorem inner_real (x y : E I) : ⟪x,y⟫_ℝ = RCLike.re ⟪x,y⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,RCLike.re_to_complex,Complex.re_sum]
  exact Finset.sum_congr rfl (fun i _ => real_inner_eq_re_inner ℂ _ _)

theorem selfadj (sa : A.IsHermitian) (x y : E I) :
    ⟪op A x, y⟫_ℝ = ⟪x, op A y⟫_ℝ := by
  rw [inner_real,inner_real]
  change RCLike.re ⟪A.toEuclideanLin x,y⟫_ℂ = RCLike.re ⟪x,A.toEuclideanLin y⟫_ℂ
  rw [←LinearMap.adjoint_inner_left,←Matrix.toEuclideanLin_conjTranspose_eq_adjoint,sa.eq]

theorem op_mul (A B : Matrix I I ℂ) (z : E I) : op A (op B z) = op (A*B) z := by
  change ((toLpLin 2 2 A) ((toLpLin 2 2 B) z)) = (toLpLin 2 2 (A*B)) z
  rw [toLpLin_mul 2 2 2]
  rfl

theorem op_smooth (A : Matrix I I ℂ) (a b : ℝ) (z : E I) :
    op (smooth A a b) z = a^2 • op A z + b^2 • z := by
  change (toLpLin 2 2 (a^2 • A + b^2 • (1 : Matrix I I ℂ))) z =
    a^2 • ((toLpLin 2 2 A) z) + b^2 • z
  rw [toLpLin_apply,toLpLin_apply,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec]
  rfl

theorem law_prob (A : Matrix I I ℂ) : IsProbabilityMeasure (law A) :=
  by unfold law; infer_instance

end Rotation

end BabaiDiameter.LogLog.Gauss
