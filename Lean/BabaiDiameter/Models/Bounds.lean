import BabaiDiameter.Orders.Standard
import BabaiDiameter.Orders.Odd
import BabaiDiameter.Models.Branch
import BabaiDiameter.Models.CharacteristicTwo

/-! Uniform size estimates for the six classical tags. -/
set_option autoImplicit false
namespace BabaiDiameter.Models
open Assembly Stated Orders CFSG.Open
variable {G : Type} [Group G] [Fintype G] [IsSimpleGroup G] {n p f : ℕ}
  (na : ¬ IsMulCommutative G)

omit [IsSimpleGroup G] in
theorem size {t : StatedLieTag} (cl : Classical t) (h : StatedClassicalModel G t n p f) :
    Size G n (p^f) (shape t n) := by
  rcases cl with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (of_linear h).1
  · exact (of_unitary h).1
  · exact (of_symplectic h).1
  · exact of_odd h
  · rcases eq_or_ne p 2 with rfl|hp
    · exact plus_two h
    exact plus_odd h hp
  · rcases eq_or_ne p 2 with rfl|hp
    · exact minus_two h
    exact minus_odd h hp

end BabaiDiameter.Models
