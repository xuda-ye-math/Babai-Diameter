import BabaiDiameter.ClassicalDegree.Linear
import BabaiDiameter.ClassicalDegree.Unitary
import BabaiDiameter.ClassicalDegree.Odd
import BabaiDiameter.ClassicalDegree.Plus
import BabaiDiameter.ClassicalDegree.Minus
import BabaiDiameter.Models.Families

/-! Uniform estimates for all six classical families, including low ranks and characteristic two. -/
set_option autoImplicit false
namespace BabaiDiameter.ClassicalDegree
open CFSG.Open Matrix BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f : ℕ}

open TauCeti

theorem growth {t : StatedLieTag} (cl : Models.Classical t) (h : StatedClassicalModel G t n p f) :
    Growth G n (p^f) := by
  rcases cl with rfl|rfl|rfl|rfl|rfl|rfl
  · exact psl h
  · exact psu h
  · exact psp h
  · exact odd h
  · exact plus h
  · exact minus h

theorem bounds [Fintype G] {t : StatedLieTag} (cl : Models.Classical t)
    (h : StatedClassicalModel G t n p f) : Bounds G 2592 7 :=
  of_growth cl h (growth cl h)

theorem carrier (c : ClassicalFamily) (r : ℕ) (q : PrimePower) (v : (c.index r q).Valid)
    [Fintype (ValidLieTypeIndex.Group ⟨_,v⟩)] :
    Bounds (ValidLieTypeIndex.Group ⟨_,v⟩) 2592 7 :=
  bounds (Models.classical_tag c r q) (Carriers.models c r q v)

end BabaiDiameter.ClassicalDegree
