import BabaiDiameter.LogLog.BridgeComplexMotion

/-! The complex coordinate matrix of a real linear map preserves composition and adjoints. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Complexification
variable {d : ℕ}

def basis (d : ℕ) := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

def mat (T : E d →L[ℝ] E d) : Matrix (Fin d) (Fin d) ℂ :=
  ((LinearMap.toMatrix (basis d) (basis d)) T.toLinearMap).map Complex.ofRealHom

theorem entry (T : E d →L[ℝ] E d) (i j : Fin d) :
    mat T i j = ((T (EuclideanSpace.single j 1) i : ℝ) : ℂ) := by
  rw [mat,Matrix.map_apply,LinearMap.toMatrix_apply,basis,
    OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply]
  rfl

theorem entry_inner (T : E d →L[ℝ] E d) (i j : Fin d) :
    mat T i j = (⟪EuclideanSpace.single i 1, T (EuclideanSpace.single j 1)⟫ : ℝ) := by
  rw [entry,EuclideanSpace.inner_single_left,map_one,one_mul]

theorem mat_id : mat (ContinuousLinearMap.id ℝ (E d)) = 1 := by
  change ((LinearMap.toMatrix (basis d) (basis d)) LinearMap.id).map Complex.ofRealHom = 1
  rw [LinearMap.toMatrix_id,Matrix.map_one _ (map_zero _) (map_one _)]

theorem mat_mul (A B : E d →L[ℝ] E d) : mat (A.comp B) = mat A * mat B := by
  change ((LinearMap.toMatrix (basis d) (basis d))
    (A.toLinearMap.comp B.toLinearMap)).map Complex.ofRealHom = _
  rw [LinearMap.toMatrix_comp (basis d) (basis d) (basis d),Matrix.map_mul]
  rfl

theorem mat_sub (A B : E d →L[ℝ] E d) : mat (A-B) = mat A-mat B := by
  ext i j : 1
  rw [Matrix.sub_apply,entry,entry,entry,sub_apply,PiLp.sub_apply,Complex.ofReal_sub]

theorem mat_add (A B : E d →L[ℝ] E d) : mat (A+B) = mat A+mat B := by
  ext i j : 1
  rw [Matrix.add_apply,entry,entry,entry,add_apply,PiLp.add_apply,Complex.ofReal_add]

theorem mat_star (A : E d →L[ℝ] E d) : star (mat A) = mat (ContinuousLinearMap.adjoint A) := by
  ext i j : 1
  rw [Matrix.star_apply,entry_inner,entry_inner,ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm]
  simp

theorem mat_norm (A : E d →L[ℝ] E d) : (mat A).frobeniusNorm = √(hs2 A) := by
  rw [Matrix.frobeniusNorm_def,Finset.sum_comm]
  simp only [entry,Complex.norm_real,hs2,PiLp.norm_sq_eq_of_L2]

end Complexification

end BabaiDiameter.LogLog.Bridge
