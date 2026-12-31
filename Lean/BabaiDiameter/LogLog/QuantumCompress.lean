import BabaiDiameter.LogLog.QuantumBlocks

/-! Pulling a label test back along the coherent isometry. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type*}

private def slice (V : Matrix ((κ × ι) × ι) (ι × ι) ℂ) (b : κ) :
    Matrix (ι × ι) (ι × ι) ℂ := Matrix.of fun i p => V ((b,i.1),i.2) p

variable [Fintype κ]

private theorem slice_coherent (X : κ → Matrix ι ι ℂ) (b : κ) :
    slice (coherent X) b = (Real.sqrt (Fintype.card κ):ℂ)⁻¹ • sharp (X b) := rfl

variable [Fintype ι]

private theorem slice_product (V Z : Matrix ((κ × ι) × ι) (ι × ι) ℂ) :
    Vᴴ * Z = ∑ b, (slice V b)ᴴ * slice Z b := by
  ext p q
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,
    slice,of_apply]

variable [DecidableEq ι]

private theorem slice_lift (Q : Matrix (κ × ι) (κ × ι) ℂ)
    (V : Matrix ((κ × ι) × ι) (ι × ι) ℂ) (b : κ) :
    slice ((Q ⊗ₖ (1:Matrix ι ι ℂ)) * V) b = ∑ a, testBlock Q b a * slice V a := by
  ext ⟨i,j⟩ p
  rw [slice,of_apply,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,slice,of_apply,testBlock,
    kronecker_apply,block,submatrix_apply]

def compressed (X : κ → Matrix ι ι ℂ) (Q : Matrix (κ × ι) (κ × ι) ℂ) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  (coherent X)ᴴ * (Q ⊗ₖ (1:Matrix ι ι ℂ)) * coherent X

variable (X : κ → Matrix ι ι ℂ) (Q : Matrix (κ × ι) (κ × ι) ℂ)

theorem compressed_trace (ρ : Matrix (ι × ι) (ι × ι) ℂ) :
    trace (ρ * compressed X Q) = trace (Q * omegaState X ρ) := by
  rw [omegaState,← trace_left,compressed,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_cycle]
  simp only [Matrix.mul_assoc]

theorem compressed_blocks :
    compressed X Q = (Fintype.card κ:ℝ)⁻¹ •
      ∑ b, ∑ a, (sharp (X b))ᴴ * testBlock Q b a * sharp (X a) := by
  rw [compressed,Matrix.mul_assoc,slice_product,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [slice_lift,Matrix.mul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [slice_coherent,slice_coherent,conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal,← mul_inv,
    sqrt_card,Matrix.mul_assoc]
  ext i j
  rw [Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_inv,
    Complex.ofReal_natCast]

theorem compressed_sub (P : Matrix (κ × ι) (κ × ι) ℂ) :
    compressed X (Q - P) = compressed X Q - compressed X P := by
  rw [compressed,kron_sub,Matrix.mul_sub,Matrix.sub_mul]
  rfl

variable [Nonempty κ] {X : κ → Matrix ι ι ℂ} (unit : ∀ a, X a ∈ unitaryGroup ι ℂ)
include unit

theorem compressed_norm : (compressed X Q).opNorm ≤ Q.opNorm := by
  have v := opNorm_le_one_of_isometry (coherent_isometry unit)
  rw [compressed]
  exact (opNorm_mul_le_left _ v).trans
    ((opNorm_mul_le_right (by rw [opNorm_conjTranspose]; exact v) _).trans
      (opNorm_kronecker_one_le _))

theorem compressed_effect [DecidableEq κ] {Q : Matrix (κ × ι) (κ × ι) ℂ}
    (pos : 0 ≤ Q) (ub : Q ≤ 1) : 0 ≤ compressed X Q ∧ compressed X Q ≤ 1 := by
  have id := Matrix.PosSemidef.one (n:=ι) (R:=ℂ)
  refine ⟨(((nonneg_iff_posSemidef.mp pos).kronecker id).conjTranspose_mul_mul_same _).nonneg,?_⟩
  refine (conjTranspose_mul_mul_le (kronecker_le_kronecker_right ub id) _).trans_eq ?_
  rw [one_kronecker_one,Matrix.mul_one,coherent_isometry unit]

end BabaiDiameter.LogLog.Quantum
