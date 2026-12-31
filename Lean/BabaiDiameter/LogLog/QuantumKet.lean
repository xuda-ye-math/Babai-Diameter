import BabaiDiameter.LogLog.QuantumMean

/-! Normalized matrix vectors. Left and right multiplication act on the
first and second registers, respectively. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type*} [Fintype ι]

def ket (U : Matrix ι ι ℂ) (i : ι × ι) : ℂ :=
  (Real.sqrt (Fintype.card ι) : ℂ)⁻¹ * U i.1 i.2

def pure (U : Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ := vecMulVec (ket U) (star (ket U))

def choi (ν : Law (Matrix ι ι ℂ)) : Matrix (ι × ι) (ι × ι) ℂ :=
  ∑ U ∈ ν.support, ν.mass U • pure U

theorem choi_eq (ν : Law (Matrix ι ι ℂ)) : choi ν = mean ν pure := rfl

theorem sqrt_card (ι : Type*) [Fintype ι] :
    (Real.sqrt (Fintype.card ι):ℂ) * (Real.sqrt (Fintype.card ι):ℂ) = Fintype.card ι := by
  rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),Complex.ofReal_natCast]

theorem pure_apply (U : Matrix ι ι ℂ) (i j : ι × ι) :
    pure U i j = (Fintype.card ι:ℂ)⁻¹ * (U i.1 i.2 * star (U j.1 j.2)) := by
  rw [pure,vecMulVec_apply,Pi.star_apply,ket,ket,star_mul',star_inv₀,Complex.star_def,Complex.conj_ofReal,
    mul_mul_mul_comm,← mul_inv, sqrt_card]

theorem outer_conj (K : Matrix κ ι ℂ) (v : ι → ℂ) :
    K * vecMulVec v (star v) * Kᴴ = vecMulVec (K *ᵥ v) (star (K *ᵥ v)) := by
  rw [mul_vecMulVec,vecMulVec_mul,star_mulVec]

variable [DecidableEq ι] {U : Matrix ι ι ℂ}

theorem ket_left (X U : Matrix ι ι ℂ) :
    ket (X * U) = (X ⊗ₖ (1:Matrix ι ι ℂ)) *ᵥ ket U := by
  funext ⟨i,j⟩
  rw [mulVec_apply,dotProduct,Fintype.sum_prod_type]
  simp only [ket,Matrix.mul_apply,Matrix.row_apply,kronecker_apply,Matrix.one_apply,
    mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem ket_right (U X : Matrix ι ι ℂ) :
    ket (U * X) = ((1:Matrix ι ι ℂ) ⊗ₖ Xᵀ) *ᵥ ket U := by
  funext ⟨i,j⟩
  rw [mulVec_apply,dotProduct,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [ket,Matrix.mul_apply,Matrix.row_apply,kronecker_apply,Matrix.one_apply,
    Matrix.transpose_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem pure_left (X U : Matrix ι ι ℂ) :
    pure (X * U) =
      (X ⊗ₖ (1:Matrix ι ι ℂ)) * pure U * (X ⊗ₖ (1:Matrix ι ι ℂ))ᴴ := by
  rw [pure,pure,ket_left,outer_conj]

theorem pure_right (U X : Matrix ι ι ℂ) :
    pure (U * X) =
      ((1:Matrix ι ι ℂ) ⊗ₖ Xᵀ) * pure U * ((1:Matrix ι ι ℂ) ⊗ₖ Xᵀ)ᴴ := by
  rw [pure,pure,ket_right,outer_conj]

theorem pure_first (hu : U ∈ unitaryGroup ι ℂ) (i j : ι) :
    ∑ k, pure U (i,k) (j,k) = ((Fintype.card ι:ℂ)⁻¹ • (1:Matrix ι ι ℂ)) i j := by
  have t : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  simp only [pure_apply,← Finset.mul_sum,Matrix.smul_apply,smul_eq_mul]
  congr 1
  rw [← t,Matrix.mul_apply]
  simp only [conjTranspose_apply]

theorem pure_second (hu : U ∈ unitaryGroup ι ℂ) (i j : ι) :
    ∑ k, pure U (k,i) (k,j) = ((Fintype.card ι:ℂ)⁻¹ • (1:Matrix ι ι ℂ)) i j := by
  have t : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hu
  simp only [pure_apply,← Finset.mul_sum,Matrix.smul_apply,smul_eq_mul]
  congr 1
  rw [← Matrix.transpose_one,← t,Matrix.transpose_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [conjTranspose_apply,mul_comm]

theorem pure_state [Nonempty ι] (hu : U ∈ unitaryGroup ι ℂ) : State (pure U) := by
  refine ⟨posSemidef_vecMulVec_self_star _,?_⟩
  rw [trace,Fintype.sum_prod_type]
  simp only [diag_apply,pure_first hu,Matrix.smul_apply,one_apply_eq,smul_eq_mul,mul_one,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀
      (show (Fintype.card ι:ℂ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

end BabaiDiameter.LogLog.Quantum
