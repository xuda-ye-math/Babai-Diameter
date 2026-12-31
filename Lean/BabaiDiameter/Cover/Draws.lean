import BabaiDiameter.Cover.Fraction

/-! Right translation of the uniform law on a nonempty finite set. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing.Tests
open Finset
variable {G : Type*} [Group G]

theorem unif_shift [DecidableEq G] {A : Finset G} (a : A.Nonempty) (k : G) :
    (unifOn A a).map (fun y => y*k) = unifOn (A.image (fun y => y*k)) (a.image _) := by
  have inj : Function.Injective (fun y : G => y*k) := fun _ _ e => mul_right_cancel e
  apply Law.ext'
  intro f
  rw [Law.ex_map,ex_unifOn,ex_unifOn,sum_image inj.injOn,card_image_of_injective _ inj]

end BabaiDiameter.Testing.Tests
