import BabaiDiameter.LogLog.QuantumBlocksMain

/-! Matrix-space pure states. Matrix.vec stacks the columns, so the
right multiplier acts by its transpose in the first register. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker Classical

def project {I : Type} (X : Matrix I I ℂ) : Matrix (I × I) (I × I) ℂ :=
  vecMulVec X.vec (star X.vec)

namespace PhaseVectors

variable {I : Type} {X Y : Matrix I I ℂ}

def column (X : Matrix I I ℂ) : Matrix (I × I) Unit ℂ := replicateCol Unit X.vec

theorem column_gram (X : Matrix I I ℂ) : column X*(column X)ᴴ = project X := by
  ext i j
  simp [column,project,Matrix.mul_apply,vecMulVec_apply]

theorem column_sub (X Y : Matrix I I ℂ) : column (X-Y) = column X-column Y := rfl

variable [Fintype I]

theorem column_norm (X : Matrix I I ℂ) : (column X).frobeniusNorm = X.frobeniusNorm := by
  apply (sq_eq_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp
  rw [frobeniusNorm_sq,frobeniusNorm_sq,Fintype.sum_prod_type,sum_comm]
  simp [column,Matrix.vec]

theorem column_action (A X B : Matrix I I ℂ) :
    (Bᵀ ⊗ₖ A)*column X = column (A*X*B) := by
  have h := kronecker_mulVec_vec A X Bᵀ
  rw [transpose_transpose] at h
  ext i j
  exact congrFun h i

theorem project_action (A X B : Matrix I I ℂ) :
    (Bᵀ ⊗ₖ A)*project X*(Bᵀ ⊗ₖ A)ᴴ = project (A*X*B) := by
  rw [project,outer_conj,kronecker_mulVec_vec,transpose_transpose,project]

theorem project_state (unit : X.frobeniusNorm = 1) : State (project X) := by
  have p := posSemidef_vecMulVec_self_star X.vec
  refine ⟨p,?_⟩
  have h := gram_frobenius (column X)
  rw [column_norm,unit,one_pow,column_gram] at h
  exact Complex.ext h.symm ((Complex.nonneg_iff.mp p.trace_nonneg).2.symm)

variable [DecidableEq I]

theorem project_distance (sx : State (project X)) (sy : State (project Y)) :
    (project X-project Y).traceNorm ≤ 2*(X-Y).frobeniusNorm := by
  rw [← column_gram] at sx sy
  have h := gram_distance sx sy
  rwa [column_gram,column_gram,← column_sub,column_norm] at h

theorem project_left (unit : X.frobeniusNorm = 1) (M : Matrix (I × I) (I × I) ℂ) :
    (project X-M*project X).traceNorm ≤ (column X-M*column X).frobeniusNorm := by
  rw [← column_gram,← Matrix.mul_assoc M,← Matrix.sub_mul]
  apply (traceNorm_mul_le_frobeniusNorm _ _).trans_eq
  rw [frobeniusNorm_conjTranspose,column_norm,unit,mul_one]

theorem action_unitary {A B : Matrix I I ℂ} (ha : A ∈ unitaryGroup I ℂ)
    (hb : B ∈ unitaryGroup I ℂ) : (Bᵀ ⊗ₖ A) ∈ unitaryGroup (I × I) ℂ := by
  have h : Aᴴ*A = 1 := mem_unitaryGroup_iff'.mp ha
  have k : B*Bᴴ = 1 := mem_unitaryGroup_iff.mp hb
  apply mem_unitaryGroup_iff'.mpr
  rw [star_eq_conjTranspose,conjTranspose_kronecker,← mul_kronecker_mul,h,
    show (Bᵀ)ᴴ = Bᴴᵀ by rfl,← transpose_mul,k,transpose_one,
    one_kronecker_one]

end PhaseVectors
end BabaiDiameter.LogLog.Quantum
