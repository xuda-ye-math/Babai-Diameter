import BabaiDiameter.Diagonal.Join

/-! Quadratic product error and polar correction on one diagonal block. -/
set_option autoImplicit false
namespace BabaiDiameter.Diagonal
open Matrix
open scoped ComplexConjugate
variable {I J K α : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {a b D τ ε : ℝ}

variable {A B : Matrix (I ⊕ J) (I ⊕ J) ℂ}

omit [DecidableEq I] [DecidableEq J] in
theorem corner_mul (A B : Matrix (I ⊕ J) (I ⊕ J) ℂ) :
    (A*B).toBlocks₁₁ = A.toBlocks₁₁*B.toBlocks₁₁ + A.toBlocks₁₂*B.toBlocks₂₁ := by
  conv_lhs => rw [← fromBlocks_toBlocks A,← fromBlocks_toBlocks B,fromBlocks_multiply,
    toBlocks_fromBlocks₁₁]

omit [DecidableEq I] [DecidableEq J] in
theorem corner_error (h : A.toBlocks₁₂.opNorm ≤ b) (k : B.toBlocks₂₁.opNorm ≤ b) :
    ((A*B).toBlocks₁₁ - A.toBlocks₁₁*B.toBlocks₁₁).opNorm ≤ b^2 := by
  rw [corner_mul,add_sub_cancel_left,sq]
  exact opNorm_mul_le_of_le h k

omit [DecidableEq I] [DecidableEq J] in
theorem corner_norm (A : Matrix (I ⊕ J) (I ⊕ J) ℂ) :
    A.toBlocks₁₁.opNorm ≤ A.opNorm := opNorm_submatrix_le A Sum.inl_injective Sum.inl_injective

theorem corner_polar (u : A ∈ unitaryGroup (I ⊕ J) ℂ) (h : A.toBlocks₂₁.opNorm ≤ b) :
    (polarUnitary A.toBlocks₁₁ - A.toBlocks₁₁).opNorm ≤ b^2 := by
  have t : Aᴴ * A = 1 := u.1
  have k : (Aᴴ).toBlocks₁₂.opNorm ≤ b :=
    (opNorm_conjTranspose A.toBlocks₂₁).trans_le h
  have e := corner_error k h
  have o : (1 : Matrix (I ⊕ J) (I ⊕ J) ℂ).toBlocks₁₁ = 1 := by
    rw [← fromBlocks_one,toBlocks_fromBlocks₁₁]
  rw [t,o] at e
  exact (polar_error _).trans e

theorem corner_close (u : A ∈ unitaryGroup (I ⊕ J) ℂ)
    (v : B ∈ unitaryGroup (I ⊕ J) ℂ)
    (h : A.toBlocks₁₂.opNorm ≤ b) (k : A.toBlocks₂₁.opNorm ≤ b) (l : B.toBlocks₂₁.opNorm ≤ b) :
    (polarUnitary A.toBlocks₁₁ * polarUnitary B.toBlocks₁₁ - (A*B).toBlocks₁₁).opNorm ≤ 3*b^2 := by
  apply (opNorm_sub_le_add_sub _ (A.toBlocks₁₁*B.toBlocks₁₁) _).trans
  rw [opNorm_sub_comm (A.toBlocks₁₁*B.toBlocks₁₁)]
  have c := (corner_norm A).trans (opNorm_le_one_of_unitary u)
  have d := opNorm_le_one_of_unitary (polar_unitary B.toBlocks₁₁)
  exact (add_le_add ((opNorm_mul_sub_mul_le c d).trans
    (add_le_add (corner_polar u k) (corner_polar v l))) (corner_error h l)).trans_eq (by ring)

end BabaiDiameter.Diagonal
