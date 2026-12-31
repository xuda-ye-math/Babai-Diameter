import BabaiDiameter.Classification.Statement
import BabaiDiameter.Reduction.Nonalternating

/-! A single order cutoff for the finite list of sporadic groups. -/

set_option autoImplicit false
namespace BabaiDiameter
open Real
universe u v
variable {G : Type u} [Group G] [Fintype G] {k X : ℝ} {S : Finset G} {w : G → ℝ}

noncomputable def sporadicMaximum : ℕ :=
  Finset.univ.sup (fun i : TauCeti.SporadicName => Nat.card i.Group)

end BabaiDiameter
