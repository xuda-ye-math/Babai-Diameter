import BabaiDiameter.Models.Branch
import BabaiDiameter.Carriers.Branches

/-! All carriers outside the bounded-degree case have a classical model with large parameter. -/
set_option autoImplicit false
namespace BabaiDiameter.Models
open Assembly Stated Orders CFSG.Open
variable {G : Type} [Group G] [Fintype G] [IsSimpleGroup G] {n p f : ℕ}
  (na : ¬ IsMulCommutative G)

open TauCeti Carriers

theorem exists_model (i : ValidLieTypeIndex) (large : ¬ LowDegree.Bounded i.Group) :
    ∃ (t : StatedLieTag) (n p f : ℕ), Classical t ∧ 49 < n ∧
      StatedClassicalModel i.Group t n p f := by
  obtain ⟨c,q,eq,_⟩ := Carriers.branch i large
  have hi := rank_large i large
  generalize i.rank = r at eq hi
  obtain ⟨u,hv⟩ := i
  change u = c.index r q at eq
  subst u
  refine ⟨_,_,_,_,classical_tag c r q,?_,models c r q hv⟩
  cases c <;> simp only [parameter] <;> omega

end BabaiDiameter.Models
