import BabaiDiameter.Linear.Cover
import BabaiDiameter.ClassSize.Saving

/-! Large commutators and intermediate support force a small centralizer. -/
set_option autoImplicit false
namespace BabaiDiameter
open Module Real OrbitSize ClassSize
open scoped commutatorElement
variable {H K V G : Type*} [Group H] [Group G] [Fintype G] [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def LargeClass (x : G) : Prop :=
  log (Nat.card (cen x)) ≤ (1-1/2^100)*log (Nat.card G)

namespace Natural
structure DenseCover (p : H →* G) (ρ : H →* (V ≃ₗ[K] V)) : Prop extends Cover p ρ where
  dense : 2*(finrank K V:ℝ)^2*log (Fintype.card K) ≤ 5*log (Nat.card G)

end Natural
end BabaiDiameter
