import BabaiDiameter.Diagonal.Halves

/-! Off-diagonal entries are bounded by an additive commutator divided by the spectral gap. -/
set_option autoImplicit false
namespace BabaiDiameter.Diagonal
open Matrix
open scoped ComplexConjugate
variable {I J K α : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {a b D τ ε : ℝ}

omit [DecidableEq I] in
theorem square_bound {A : Matrix I I ℂ} (p : 0 ≤ ε) (h : ∀ i j, ‖A i j‖ ≤ ε) :
    A.opNorm ≤ (Fintype.card I:ℝ)*ε := by
  refine (opNorm_le_frobeniusNorm _).trans ((frobeniusNorm_le_of_norm_apply_le p h).trans_eq ?_)
  rw [Real.sqrt_mul_self (Nat.cast_nonneg _)]

theorem across {A : Matrix I I ℂ} {d : I → ℂ} {i j : I}
    (err : (diagonal d * A - A * diagonal d).opNorm ≤ a)
    (cost : a ≤ τ*ε) (sep : τ < ‖d i - d j‖) (tp : 0 < τ) :
    ‖A i j‖ ≤ ε := by
  have t := (norm_apply_le_opNorm _ i j).trans (err.trans cost)
  rw [Matrix.sub_apply,diagonal_mul,mul_diagonal,mul_comm (A i j),← sub_mul,norm_mul] at t
  apply le_of_mul_le_mul_left _ tp
  exact (mul_le_mul_of_nonneg_right sep.le (norm_nonneg _)).trans t

theorem off {f : α → Matrix (I ⊕ J) (I ⊕ J) ℂ} (p : Family f a) (x : α)
    {d : I ⊕ J → ℂ} (diag : f x = diagonal d)
    (tp : 0 < τ) (ep : 0 ≤ ε) (cost : a ≤ τ*ε)
    (size : (Fintype.card (I ⊕ J):ℝ)*ε ≤ b)
    (sep : ∀ i j, τ < ‖d (.inl i) - d (.inr j)‖) : Off f b := by
  intro y
  have t := p.error x y
  rw [diag] at t
  apply le_trans _ size
  apply square_bound ep
  intro i j
  cases i <;> cases j
  · simpa only [Matrix.sub_apply,join,fromBlocks_apply₁₁,toBlocks₁₁,of_apply,
      sub_self,norm_zero] using ep
  · simp only [Matrix.sub_apply,join,fromBlocks_apply₁₂,Matrix.zero_apply,sub_zero]
    exact across t cost (sep _ _) tp
  · simp only [Matrix.sub_apply,join,fromBlocks_apply₂₁,Matrix.zero_apply,sub_zero]
    exact across t cost (by rw [norm_sub_rev]; exact sep _ _) tp
  · simpa only [Matrix.sub_apply,join,fromBlocks_apply₂₂,toBlocks₂₂,of_apply,
      sub_self,norm_zero] using ep

end BabaiDiameter.Diagonal
