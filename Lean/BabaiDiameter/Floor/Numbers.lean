import BabaiDiameter.Testing.Order

/-! A coefficient below the floor would force two incompatible moment estimates. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing.Scale
open Real
variable (s : Scale)

theorem floor_order : exp (-(3*s.W)) ≤ exp (-(2*s.W)) :=
  exp_le_exp.mpr (by linarith only [s.wp])

theorem floor_gap : exp (-s.W)+3*s.ε ≤ exp (1-s.W) := by
  have rel := s.rel (show exp (-(3*s.W)) ≤ exp (-s.W)
    from exp_le_exp.mpr (by linarith only [s.wp]))
  rw [sub_eq_add_neg,exp_add]
  linarith only [rel,mul_le_mul_of_nonneg_right s.zs (exp_pos (-s.W)).le,
    mul_le_mul_of_nonneg_right (add_one_le_exp 1) (exp_pos (-s.W)).le,exp_pos (-s.W)]

theorem floor_lt :
    s.τ * exp (s.W*s.n)^2 * ((1+s.ζ)*exp (-(2*s.W)))^(4*s.n) <
      exp (-s.W)^(4*s.n) := by
  have sn := s.zp
  have tp := s.τ_pos
  rw [add_comm 1 s.ζ]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      (add_one_le_exp s.ζ) (exp_pos (-(2*s.W))).le) (4*s.n)) (by positivity))
  rw [τ,← exp_nat_mul,← exp_add,← exp_add,← exp_nat_mul,← exp_add,← exp_nat_mul,exp_lt_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right s.zs s.npos.le,
    mul_le_mul_of_nonneg_right s.wp s.npos.le,s.npos]

end BabaiDiameter.Testing.Scale
