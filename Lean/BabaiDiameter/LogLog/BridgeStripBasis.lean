import BabaiDiameter.LogLog.BridgeVolume

/-! Spectral coordinates and the squared Hilbert–Schmidt norm. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Strip
open ContinuousLinearMap

variable {d : ℕ} {A C : E d →L[ℝ] E d}

theorem hs2_sum (A : E d →L[ℝ] E d) (b : OrthonormalBasis (Fin d) ℝ (E d)) :
    hs2 A = ∑ i, ‖A (b i)‖^2 := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have eq : hs2 (adjoint A) = ∑ i, ‖adjoint A (e i)‖^2 := by
    simp only [hs2,e,EuclideanSpace.basisFun_apply]
  rw [← hs2_adjoint A,eq]
  conv_lhs =>
    enter [2,i]
    rw [← b.sum_sq_inner_left]
  simp_rw [adjoint_inner_left]
  rw [Finset.sum_comm]
  simp_rw [e.sum_sq_inner_right]

structure Diag (A : E d →L[ℝ] E d) where
  b : OrthonormalBasis (Fin d) ℝ (E d)
  val : Fin d → ℝ
  eig : ∀ i, A (b i) = val i • b i

def diagonalize (sym : A.toLinearMap.IsSymmetric) : Diag A := by
  have h : Module.finrank ℝ (E d) = d := by simp [E]
  exact ⟨sym.eigenvectorBasis h, sym.eigenvalues h, sym.apply_eigenvectorBasis h⟩

def gram (C : E d →L[ℝ] E d) := C.comp (adjoint C)

theorem gram_sym (C : E d →L[ℝ] E d) : (gram C).toLinearMap.IsSymmetric := by
  have h := LinearMap.isSymmetric_self_comp_adjoint C.toLinearMap
  rw [adjoint_toLinearMap] at h
  exact h

namespace Diag
variable (q : Diag A)

theorem coord (i : Fin d) (x : E d) : ⟪q.b i,A x⟫ = q.val i * ⟪q.b i,x⟫ := by
  conv_lhs =>
    arg 3
    rw [← q.b.sum_repr' x]
  rw [map_sum,inner_sum]
  simp only [map_smul,q.eig,real_inner_smul_right,q.b.inner_eq_ite,mul_ite,mul_zero,mul_one]
  rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ i),mul_comm]

theorem inner_sum (x y : E d) :
    ⟪x,A y⟫ = ∑ i, q.val i * ⟪q.b i,x⟫ * ⟪q.b i,y⟫ := by
  rw [← q.b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [q.coord,real_inner_comm x]
  ring

include q in
theorem selfadjoint : adjoint A = A := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℝ
  intro y
  rw [adjoint_inner_right, real_inner_comm x (A y), q.inner_sum, q.inner_sum y]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem trace : LinearMap.trace ℝ (E d) A.toLinearMap = ∑ i, q.val i := by
  rw [LinearMap.trace_eq_sum_inner _ q.b]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪q.b i,A (q.b i)⟫ = _
  rw [q.eig,real_inner_smul_right,q.b.inner_eq_ite,ite_eq_left rfl,mul_one]

end Diag

end Strip

end BabaiDiameter.LogLog.Bridge
