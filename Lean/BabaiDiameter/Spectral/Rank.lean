import BabaiDiameter.Spectral.Cut

/-! Projection rank is stable in a Hilbert-Schmidt ball of radius one. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real
open scoped ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I] {P Q A : Matrix I I ℂ}

theorem projection_rank_sq (p : IsStarProjection P) :
    P.frobeniusNorm^2 = (P.rank:ℝ) := by
  rw [p.frobeniusNorm_sq,p.trace_eq_rank]
  simp

end BabaiDiameter
