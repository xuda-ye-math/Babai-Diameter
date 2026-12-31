import BabaiDiameter.Testing.Order

/-! A coefficient below the floor would force two incompatible moment estimates. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing.Scale
open Real
variable (s : Scale)

theorem floor_order : exp (-(3*s.W)) ≤ exp (-(2*s.W)) :=
  exp_le_exp.mpr (by linarith only [s.wp])

end BabaiDiameter.Testing.Scale
