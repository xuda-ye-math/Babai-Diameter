import BabaiDiameter.Classification.Reduction

/-! The six classical families in the classification index. -/
set_option autoImplicit false
namespace BabaiDiameter
open TauCeti
universe u

inductive ClassicalFamily where
  | linear
  | unitary
  | oddOrthogonal
  | symplectic
  | evenPlus
  | evenMinus
  deriving DecidableEq

instance : Fintype ClassicalFamily where
  elems := {.linear,.unitary,.oddOrthogonal,.symplectic,.evenPlus,.evenMinus}
  complete x := by cases x <;> simp

def ClassicalFamily.index (f : ClassicalFamily) (r : ℕ) (q : PrimePower) : LieTypeIndex :=
  match f with
  | .linear => .A r q
  | .unitary => .twistedA r q
  | .oddOrthogonal => .B r q
  | .symplectic => .C r q
  | .evenPlus => .D r q
  | .evenMinus => .twistedD r q

end BabaiDiameter
