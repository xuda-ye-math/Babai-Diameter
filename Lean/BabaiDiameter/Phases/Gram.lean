import BabaiDiameter.Phases.Pairing
import Shared.LinearAlgebra.MinMax

/-! A trace-rank inequality for Gram matrices of unnormalized unitary operators. -/
set_option autoImplicit false
namespace BabaiDiameter.Phases
open Matrix HS Finset
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
    (f : K → Matrix I I ℂ)

def operatorArray : Matrix (I × I) K ℂ := of fun i k => HS.vec (f k) i

omit [DecidableEq I] [Fintype K] in
theorem inner (i j : K) : ((operatorArray f)ᴴ*operatorArray f) i j = pair (f i) (f j) := by
  rw [← vec_ip]
  rfl

omit [Fintype K] in
theorem diagonal_entry (h : ∀ k, f k ∈ unitaryGroup I ℂ) (i : K) :
    pair (f i) (f i) = Fintype.card I := by
  rw [pair,show (f i)ᴴ * f i = 1 from (h i).1,trace_one]

theorem trace_lower (h : ∀ k, f k ∈ unitaryGroup I ℂ) :
    ((Fintype.card K:ℝ)*Fintype.card I)^2 ≤
      (Fintype.card I:ℝ)^2 * ∑ i, ∑ j, ‖pair (f i) (f j)‖^2 := by
  classical
  let A := (operatorArray f)ᴴ*operatorArray f
  have u : A.IsHermitian := isHermitian_conjTranspose_mul_self _
  have le : A.rank ≤ Fintype.card I ^ 2 := by
    rw [sq,← Fintype.card_prod]
    exact (rank_mul_le_right _ _).trans (rank_le_card_height _)
  have d : A.trace.re = (Fintype.card K:ℝ)*Fintype.card I := by
    change (∑ i, ((operatorArray f)ᴴ*operatorArray f) i i).re = _
    rw [Complex.re_sum]
    simp only [inner,diagonal_entry f h,Complex.natCast_re,sum_const,
      card_univ,nsmul_eq_mul]
  have b : A.trace.re ^ 2 ≤ (A.rank:ℝ)*(A*A).trace.re := u.re_trace_sq_le_rank_mul
  have t := hs_norm_sq A
  rw [u.eq] at t
  rw [d,← t] at b
  apply b.trans
  apply mul_le_mul _ _ (sq_nonneg _) (sq_nonneg _)
  · exact_mod_cast le
  · rw [frobeniusNorm_sq]
    simp only [A,inner,le_refl]

end BabaiDiameter.Phases
