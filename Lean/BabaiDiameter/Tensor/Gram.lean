import BabaiDiameter.Tensor.Rank

/-! Rank and small off-diagonal entries bound the number of unit diagonal entries. -/
set_option autoImplicit false
namespace BabaiDiameter.Tensor
open Matrix Finset Real
open scoped ComplexConjugate Classical
variable {I J : Type*} [Fintype I] [Fintype J] {n d : ℕ} {z t Y : ℝ} {K : Matrix J J ℂ}

theorem trace (h : K.IsHermitian) (diag : ∀ x, K x x = 1) :
    (Fintype.card J : ℝ)^2 ≤ K.rank * (K.frobeniusNorm^2) := by
  have e : K.trace.re = Fintype.card J := by simp [Matrix.trace,Matrix.diag_apply,diag]
  have b : K.trace.re^2 ≤ (K.rank:ℝ)*(K*K).trace.re := h.re_trace_sq_le_rank_mul
  have c := hs_norm_sq K
  rw [h.eq] at c
  rwa [e,← c] at b

theorem off_diag (diag : ∀ x, K x x = 1) (off : ∀ x y, x ≠ y → ‖K x y‖ ≤ z)
    (n : ℕ) : (power K n).frobeniusNorm^2 ≤ Fintype.card J*(1 + Fintype.card J*(z^2)^n) := by
  have row (x : J) : ∑ y, ‖power K n x y‖^2 ≤ 1 + Fintype.card J*(z^2)^n := by
    have entry (y) : ‖power K n x y‖^2 ≤ (if x=y then (1:ℝ) else 0) + (z^2)^n := by
      split
      · rename_i e
        simp only [power,of_apply,← e,diag,one_pow,norm_one]
        exact le_add_of_nonneg_right (by positivity)
      · rename_i e
        rw [zero_add,power,of_apply,norm_pow,← pow_mul,Nat.mul_comm,pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (off x y e) _) _
    exact (sum_le_sum (s:=univ) (fun y _ => entry y)).trans_eq (by simp [sum_add_distrib])
  rw [frobeniusNorm_sq]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun i _ => row i)

theorem packing (h : K.IsHermitian) (diag : ∀ x, K x x = 1)
    (off : ∀ x y, x ≠ y → ‖K x y‖ ≤ z) {a b : J → I → ℂ}
    (e : ∀ x y, K x y = ∑ i, a x i * b y i)
    (small : ((Fintype.card I + n - 1).choose n:ℝ) * (z^2)^n ≤ 1/2) :
    (Fintype.card J:ℝ) ≤ 2 * (Fintype.card I + n - 1).choose n := by
  have t := trace (hermitian h n) (fun x => by simp [power,diag])
  have l := t.trans (mul_le_mul (Nat.cast_le.mpr (rank e n)) (off_diag diag off n)
    (sq_nonneg _) (Nat.cast_nonneg _))
  by_cases j : Fintype.card J = 0
  · rw [j,Nat.cast_zero]
    positivity
  have pos : 0 < (Fintype.card J:ℝ) := by positivity
  rw [sq (Fintype.card J:ℝ),mul_left_comm] at l
  linarith only [le_of_mul_le_mul_left l pos,
    mul_le_mul_of_nonneg_left small pos.le]

end BabaiDiameter.Tensor
