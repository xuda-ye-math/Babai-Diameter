import BabaiDiameter.Foundations.Regular
import BabaiDiameter.Models.Alternative
import BabaiDiameter.Models.Threshold

/-! Instantiate the local-model argument on the regular representation.
A failure produces common witnesses, with no family of separated endpoints
at the required scales. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real Vtlean.NonVN
universe u
variable {G : Type u} [Group G] [Fintype G] {k X R : ℝ}
  {S A : Finset G} {v : G → ℝ} {r : ℕ}

variable [DecidableEq G]
noncomputable def regularAction (G : Type u) [Group G] [Fintype G] [DecidableEq G] :
    UnitaryAction G G where
  rep := ⟨⟨UnitaryRep.ofMulAction G G, map_one _⟩, map_mul _⟩
  unitary := (UnitaryRep.ofMulAction G G).mem_unitaryGroup

theorem regularAction_apply (g : G) : (regularAction G).rep g = UnitaryRep.ofMulAction G G g := rfl

end BabaiDiameter
