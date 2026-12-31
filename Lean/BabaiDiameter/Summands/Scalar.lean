import BabaiDiameter.Sections.Singleton
import BabaiDiameter.Sections.Remainder

/-! A perfect group acting by scalars must fix every vector. -/
set_option autoImplicit false
namespace BabaiDiameter.Summands
open Subgroup Module
open scoped commutatorElement
variable {G V ι : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {A : Subgroup G} {ρ : Representation ℂ G V} {W : Submodule ℂ V}

def FreeOfFixed (ρ : Representation ℂ G V) (A : Subgroup G) : Prop :=
  ∀ x : V, (∀ g ∈ A, ρ g x = x) → x = 0

end BabaiDiameter.Summands
