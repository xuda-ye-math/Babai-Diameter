import BabaiDiameter.Models.Orthogonal
import BabaiDiameter.Models.Standard
import BabaiDiameter.Carriers.Models

/-! At large rank each classical tag reduces the matrix-cover problem to the corresponding order estimate. -/
set_option autoImplicit false
namespace BabaiDiameter.Models
open Assembly Stated Orders CFSG.Open
variable {G : Type} [Group G] [Fintype G] [IsSimpleGroup G] {n p f : ℕ}
  (na : ¬ IsMulCommutative G)

open TauCeti Carriers

def shape (t : StatedLieTag) (n : ℕ) : ℕ :=
  match t with
  | .PSL | .PSU => n*(n-1)
  | _ => Orders.exponent n

def Classical (t : StatedLieTag) : Prop :=
  t = .PSL ∨ t = .PSU ∨ t = .PSp ∨ t = .POmegaOdd ∨ t = .POmegaPlus ∨ t = .POmegaMinus

theorem classical_tag (c : ClassicalFamily) (r : ℕ) (q : PrimePower) :
    Classical (tag c r q) := by
  cases c <;> simp only [tag] <;> try split
  all_goals simp [Classical]

include na in
theorem branch {t : StatedLieTag} (cl : Classical t) (hi : 49 < n)
    (h : StatedClassicalModel G t n p f)
    (sz : Size G n (p^f) (shape t n)) : Covered G := by
  rcases cl with rfl|rfl|rfl|rfl|rfl|rfl
  · exact linear na hi h sz
  · exact unitary na hi h sz
  · exact symplectic na hi h sz
  · exact odd na hi h sz
  · exact plus na hi h sz
  · exact minus na hi h sz

end BabaiDiameter.Models
