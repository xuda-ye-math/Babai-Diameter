import BabaiDiameter.Spectral.Cut

/-! Projection rank is stable in a Hilbert-Schmidt ball of radius one. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real
open scoped ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I] {P Q A : Matrix I I ℂ}

theorem projection_pair_le (p : IsStarProjection P) (a : A.PosSemidef) :
    hs P A ≤ A.trace.re := by
  have u := p.one_sub.posSemidef.re_trace_mul_nonneg a
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,RCLike.re_to_complex,Complex.sub_re] at u
  rwa [hs,p.conjTranspose_eq,← sub_nonneg]

theorem projection_rank_sq (p : IsStarProjection P) :
    P.frobeniusNorm^2 = (P.rank:ℝ) := by
  rw [p.frobeniusNorm_sq,p.trace_eq_rank]
  simp

theorem projection_rank_le (p : IsStarProjection P) (q : IsStarProjection Q)
    (close : (P-Q).frobeniusNorm < 1) : P.rank ≤ Q.rank := by
  have u := projection_pair_le p q.posSemidef
  rw [q.trace_eq_rank,Complex.natCast_re] at u
  have le := pow_lt_pow_left₀ close (frobeniusNorm_nonneg _) (by decide : 2 ≠ 0)
  rw [one_pow,hs_sub_sq,projection_rank_sq p,projection_rank_sq q] at le
  have low : (P.rank:ℝ) < Q.rank + 1 := by linarith only [le,u]
  exact Nat.le_of_lt_succ (by exact_mod_cast low)

theorem projection_rank_eq (p : IsStarProjection P) (q : IsStarProjection Q)
    (close : (P-Q).frobeniusNorm < 1) : P.rank = Q.rank := by
  have a := projection_rank_le p q close
  rw [frobeniusNorm_sub_comm] at close
  exact a.antisymm (projection_rank_le q p close)

theorem projection_overlap (p : IsStarProjection P) (q : IsStarProjection Q) :
    (P-Q).frobeniusNorm^2 =
      (P.rank:ℝ) + (Q.rank:ℝ) - 2*(P*Q).trace.re := by
  rw [hs_sub_sq,projection_rank_sq p,projection_rank_sq q,hs,p.conjTranspose_eq]
  ring

end BabaiDiameter
