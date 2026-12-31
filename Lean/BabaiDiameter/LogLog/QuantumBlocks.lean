import BabaiDiameter.LogLog.QuantumCut

/-! Blocks of observables on a label register and their extensions by an
identity on the auxiliary register. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type*}

def block (Q : Matrix (κ × ι) (κ × ι) ℂ) (b a : κ) : Matrix ι ι ℂ :=
  Q.submatrix (Prod.mk b) (Prod.mk a)

def testBlock [DecidableEq ι] (Q : Matrix (κ × ι) (κ × ι) ℂ) (b a : κ) :
    Matrix (ι × ι) (ι × ι) ℂ := block Q b a ⊗ₖ (1:Matrix ι ι ℂ)

variable (Q P : Matrix (κ × ι) (κ × ι) ℂ) (b a : κ)

theorem block_sub : block (Q - P) b a = block Q b a - block P b a := rfl

theorem block_adjoint : block Qᴴ b a = (block Q a b)ᴴ := rfl

theorem kron_sub {α : Type*} (X Y : Matrix ι ι ℂ) (Z : Matrix α α ℂ) :
    (X - Y) ⊗ₖ Z = X ⊗ₖ Z - Y ⊗ₖ Z := by
  ext i j
  rw [kronecker_apply,Matrix.sub_apply,Matrix.sub_apply,kronecker_apply,kronecker_apply,sub_mul]

theorem kron_sum {α J : Type*} [Fintype J] (X : J → Matrix ι ι ℂ) (Z : Matrix α α ℂ) :
    (∑ j, X j) ⊗ₖ Z = ∑ j, X j ⊗ₖ Z := by
  ext ⟨i,r⟩ ⟨j,s⟩
  simp only [kronecker_apply,Matrix.sum_apply,Finset.sum_mul]

variable [Fintype κ] [Fintype ι]

theorem block_mul : block (Q * P) b a = ∑ c, block Q b c * block P c a := by
  ext i j
  simp only [block,submatrix_apply,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type]

theorem block_norm : (block Q b a).opNorm ≤ Q.opNorm :=
  opNorm_submatrix_le Q (Prod.mk_right_injective b) (Prod.mk_right_injective a)

theorem trace_left (Q : Matrix κ κ ℂ) (Ω : Matrix (κ × ι) (κ × ι) ℂ) [DecidableEq ι] :
    trace ((Q ⊗ₖ (1:Matrix ι ι ℂ)) * Ω) = trace (Q * leftMarginal Ω) := by
  rw [trace,Fintype.sum_prod_type,trace]
  simp only [diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,Matrix.one_apply,
    mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    leftMarginal,of_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [Fintype ι] in
theorem right_as_sum : rightMarginal Q = ∑ b, block Q b b := by
  ext i j
  simp only [rightMarginal,of_apply,Matrix.sum_apply,block,submatrix_apply]

theorem trace_right : trace (rightMarginal Q) = trace Q := by
  rw [trace,trace,Fintype.sum_prod_type,Finset.sum_comm]
  rfl

variable [DecidableEq κ]

theorem block_kron_right (Y : Matrix ι ι ℂ) :
    block (Q * ((1:Matrix κ κ ℂ) ⊗ₖ Y)) b a = block Q b a * Y := by
  ext i j
  simp only [block,submatrix_apply,Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,
    Matrix.one_apply,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,← Finset.ite_sum_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem block_kron_left (Y : Matrix ι ι ℂ) :
    block (((1:Matrix κ κ ℂ) ⊗ₖ Y) * Q) b a = Y * block Q b a := by
  ext i j
  simp only [block,submatrix_apply,Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,
    Matrix.one_apply,ite_mul,one_mul,zero_mul,← Finset.ite_sum_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem block_commutator (Y : Matrix ι ι ℂ) :
    (block Q b a * Y - Y * block Q b a).opNorm ≤
      (Q * ((1:Matrix κ κ ℂ) ⊗ₖ Y) - ((1:Matrix κ κ ℂ) ⊗ₖ Y) * Q).opNorm := by
  rw [← block_kron_right,← block_kron_left,← block_sub]
  exact block_norm _ _ _

variable [DecidableEq ι]

omit [Fintype κ] [Fintype ι] in
theorem block_one : block (1:Matrix (κ × ι) (κ × ι) ℂ) b b = 1 := by
  ext i j
  simp only [block,submatrix_apply,Matrix.one_apply,Prod.mk.injEq,true_and]

omit [Fintype ι] in
theorem right_le_card {Q : Matrix (κ × ι) (κ × ι) ℂ} (ub : Q ≤ 1) :
    rightMarginal Q ≤ (Fintype.card κ:ℝ) • (1:Matrix ι ι ℂ) := by
  rw [right_as_sum]
  have term (b : κ) : block Q b b ≤ 1 :=
    (submatrix_le_submatrix ub (Prod.mk b)).trans_eq (block_one b)
  apply (Finset.sum_le_sum fun b _ => term b).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]

omit [DecidableEq κ] in
theorem sum_testBlock :
    ∑ b, ∑ a, testBlock Q b a * (testBlock Q b a)ᴴ =
      rightMarginal (Q * Qᴴ) ⊗ₖ (1:Matrix ι ι ℂ) := by
  simp only [right_as_sum,block_mul,block_adjoint,kron_sum,testBlock,conjTranspose_kronecker,
    conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul]

end BabaiDiameter.LogLog.Quantum
