import BabaiDiameter.Foundations.Displacement
import BabaiDiameter.Foundations.Conjugates
import Mathlib.Analysis.Complex.ExponentialBounds
import BabaiDiameter.Bounds.SmallOrder
import BabaiDiameter.Bounds.Alternating

set_option autoImplicit false

namespace BabaiDiameter
open Real
universe u

def IsAlternatingCopy (G : Type u) [Group G] : Prop :=
  ∃ n : ℕ, 5 ≤ n ∧ Nonempty (G ≃* alternatingGroup (Fin n))

end BabaiDiameter
