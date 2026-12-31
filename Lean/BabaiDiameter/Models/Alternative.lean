import BabaiDiameter.Models.Separation
import BabaiDiameter.Models.Alphabet
import BabaiDiameter.Models.Budgets

/-! Exact alternative between a separating model of small degree and a
sequence that is simultaneously close to the identity on every tested range. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Vtlean.NonVN Real
open scoped Matrix.Norms.L2Operator commutatorElement
variable {G : Type*} [Group G] {I : Type*} [Fintype I] [DecidableEq I]
  {V : BallSystem G} {S A : Finset G} {k X R Q : ℝ}

namespace UnitaryAction
variable (U : UnitaryAction G I)

structure AdmissibleProjection (Ω : Finset G) (Q : ℝ) (r : ℕ) (E : Matrix I I ℂ) : Prop where
  projection : IsStarProjection E
  nonzero : E ≠ 0
  small : E.rank < r
  almost : ∀ x ∈ Ω, U.leak E x ≤ 1/Q^6

end UnitaryAction
end BabaiDiameter
