import BabaiDiameter.Uniform.Bounds
import BabaiDiameter.Orders.Parts

/-! The size lower bound absorbs a linear factor in rank and extension degree. -/
set_option autoImplicit false
namespace BabaiDiameter.Uniform
open FactorAction Real
variable {G H : Type*} [Group G] [Group H] {C D : ℝ} {b a n f p q d : ℕ}

theorem rank_field {m : ℕ} (pos : 0 < m) (hp : p.Prime)
    (le : (p^f)^n ≤ m * 4) : (n:ℝ) * f ≤ 2 * (2 + log m) := by
  have hl : 2^(n*f) ≤ m*4 := by
    rw [mul_comm,pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left hp.two_le _) _).trans le
  have t := log_le_log (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr hl)
  push_cast at t
  rw [log_pow,log_mul (by positivity) (by norm_num),show (4:ℝ) = 2^2 by norm_num,log_pow] at t
  push_cast at t
  have a := mul_le_mul_of_nonneg_left Vtlean.NonVN.half_le_log_two
    (show 0 ≤ (n : ℝ)*f by positivity)
  linarith [log_two_lt_d9]

theorem outer_small [Finite G] (le : ((inn G).index:ℝ) ≤ 48 * (2 + log (Nat.card G))) :
    Outer G 7 := by
  have t := base G
  have z := pow_le_pow_left₀ (by norm_num) t 6
  refine le.trans ?_
  rw [show 7 = 6 + 1 by decide,pow_succ]
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

theorem classical_outer {T : Type} [Group T] [Finite T] (hp : p.Prime)
    (size : Orders.Size T n (p^f) a) (ord : Orders.Outer T n f) : Outer T 7 := by
  apply outer_small
  have l := rank_field Nat.card_pos hp size.1
  have h : (inn T).index ≤ 24 * n * f := ord
  have e : ((inn T).index:ℝ) ≤ 24 * n * f := by exact_mod_cast h
  linarith only [l,e]

end BabaiDiameter.Uniform
