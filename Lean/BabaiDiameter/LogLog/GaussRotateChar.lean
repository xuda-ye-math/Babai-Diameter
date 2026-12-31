import BabaiDiameter.LogLog.GaussRotateData

/-! Dual characteristic functions of the covariance law and its independent product. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss

open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Rotation
open ContinuousLinearMap
variable {A : Matrix I I ℂ}

def gaussianChar (r : ℝ) : ℂ := Complex.exp (-r/2 : ℂ)

theorem char_add (s t : ℝ) :
    gaussianChar s * gaussianChar t = gaussianChar (s+t) := by
  unfold gaussianChar
  rw [←Complex.exp_add,Complex.ofReal_add]
  congr 1
  ring

theorem char_law (ps : A.PosSemidef) (x : E I) :
    charFunDual (law A) (InnerProductSpace.toDual ℝ (E I) x) =
      gaussianChar ⟪x,op A x⟫_ℝ := by
  let D := InnerProductSpace.toDual ℝ (E I)
  let S := CFC.sqrt A
  have sa : S.IsHermitian := (posSemidef_sqrt A).isHermitian
  have sq : S*S = A := ps.sqrt_mul_self
  have eq : (D x).comp (op S) = D (op S x) := by
    ext z
    change ⟪x,op S z⟫_ℝ = ⟪op S x,z⟫_ℝ
    exact (selfadj sa x z).symm
  have norm : ‖op S x‖^2 = ⟪x,op A x⟫_ℝ := by
    rw [←real_inner_self_eq_norm_sq,selfadj sa,op_mul,sq]
  change charFunDual ((stdGaussian (E I)).map (op S)) (D x) = _
  rw [charFunDual_map,eq,charFunDual_stdGaussian,D.norm_map,gaussianChar,
    ←Complex.ofReal_pow,norm]

theorem char_pair (ps : A.PosSemidef) (L : StrongDual ℝ (E I × E I)) (x y : E I)
    (left : ∀ z, L (z,0) = ⟪x,z⟫_ℝ) (right : ∀ z, L (0,z) = ⟪y,z⟫_ℝ) :
    charFunDual ((law A).prod (stdGaussian (E I))) L =
      gaussianChar (⟪x,op A x⟫_ℝ + ‖y‖^2) := by
  let D := InnerProductSpace.toDual ℝ (E I)
  have l : L.comp (inl ℝ (E I) (E I)) = D x := by ext z; exact left z
  have r : L.comp (inr ℝ (E I) (E I)) = D y := by ext z; exact right z
  let _ := law_prob A
  rw [charFunDual_prod,l,r,char_law ps,charFunDual_stdGaussian,D.norm_map,←char_add]
  unfold gaussianChar
  rw [Complex.ofReal_pow]

end Rotation

end BabaiDiameter.LogLog.Gauss
