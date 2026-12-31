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

end BabaiDiameter.Tensor
