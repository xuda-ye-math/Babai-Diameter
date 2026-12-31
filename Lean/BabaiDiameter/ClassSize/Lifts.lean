import BabaiDiameter.Restriction.Maximum
import BabaiDiameter.Linear.Central

/-! The central ambiguity costs the images of two vectors, even without
a scalar description of the center. -/
set_option autoImplicit false
namespace BabaiDiameter.ClassSize
open Module Submodule OrbitSize Restriction Real
open scoped commutatorElement
variable {H K V G : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]
  [Group G] {ρ : H →* (V ≃ₗ[K] V)} {p : H →* G}

def cen {A : Type*} [Group A] (x : A) := Subgroup.centralizer ({x} : Set A)

theorem mem_cen {A : Type*} [Group A] {x y : A} : y ∈ cen x ↔ Commute y x :=
  Subgroup.mem_centralizer_singleton_iff

end BabaiDiameter.ClassSize
