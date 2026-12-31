import BabaiDiameter.LogLog.WindowPrefixEnergy

/-! The truncation tail and all tilted prefix failures fit in the energy floor. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window.Prefix
open Real
variable {k X b B : ℝ}

noncomputable def cutoff (k X : ℝ) := ⌈walkScale k X * X ^ 12⌉₊

variable (reg : Regime k X)
include reg

theorem cutoff_bound : (cutoff k X : ℝ) ≤ 2 * radiusScale k X ^ 201 := by
  have xp := reg.positive
  have wp := zero_lt_one.trans reg.walkScale_large
  have qp : 1 ≤ radiusScale k X := by linarith only [reg.scale_large]
  have le := mul_le_mul_of_nonneg_left
    (reg.dominates_fixed (by decide : 12 ≤ 10 ^ 20)) wp.le
  rw [walkScale_eq, ← pow_succ] at le
  unfold cutoff
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  rw [walkScale_eq, two_mul]
  exact add_le_add le (one_le_pow₀ qp)

theorem tilt_survival (hi : b ≤ X ^ 8) :
    exp b * survival (2 * walkScale k X) ^ cutoff k X ≤ exp (-3 * X) := by
  have wp := zero_lt_one.trans reg.walkScale_large
  have stop := lengthWeight_exp reg.twice_walkScale (cutoff k X)
  apply (mul_le_mul_of_nonneg_left stop (exp_pos _).le).trans
  rw [← exp_add, exp_le_exp]
  have d : -((cutoff k X : ℕ) : ℝ) / (2 * walkScale k X) ≤ -(X ^ 12 / 2) := by
    rw [div_le_iff₀ (by positivity)]
    unfold cutoff
    linarith only [Nat.le_ceil (walkScale k X * X ^ 12)]
  have large : 8 ≤ X ^ 4 :=
    (by linarith only [reg.large] : 8 ≤ X).trans (le_self_pow₀ reg.xpos (by decide))
  have le := mul_le_mul_of_nonneg_left large (by positivity : 0 ≤ X ^ 8)
  rw [← pow_add] at le
  change X ^ 8 * 8 ≤ X ^ 12 at le
  linarith only [hi, d, le, le_self_pow₀ reg.xpos (by decide : 8 ≠ 0)]

theorem prefix_count :
    2 * walkScale k X * (cutoff k X : ℝ) ≤ radiusScale k X ^ 402 := by
  have wp := zero_lt_one.trans reg.walkScale_large
  have qp : 0 < radiusScale k X := exp_pos _
  apply (mul_le_mul_of_nonneg_left (cutoff_bound reg) (by positivity : 0 ≤ 2 * walkScale k X)).trans
  rw [walkScale_eq, mul_mul_mul_comm, ← pow_add]
  change 2 * 2 * radiusScale k X ^ 401 ≤ _
  rw [pow_succ' (radiusScale k X) 401]
  exact mul_le_mul_of_nonneg_right (by linarith only [reg.scale_large]) (by positivity)

theorem tilt_prefix (room : b + X ^ 2 ≤ B) :
    exp b * (2 * walkScale k X * (cutoff k X : ℝ) * exp (-B)) ≤ exp (-3 * X) := by
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (prefix_count reg)
    (exp_pos (-B)).le) (exp_pos b).le).trans
  rw [radiusScale, ← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp, Nat.cast_ofNat]
  have le := mul_le_mul_of_nonneg_right reg.big.le reg.log_pos.le
  rw [← sq] at le
  linarith only [room, le, reg.log_square, mul_le_mul_of_nonneg_right reg.large reg.positive.le,
    reg.positive]

theorem factor :
    (2 * (cutoff k X : ℝ) + 1) ^ 2 * 2 + 32 ≤ radiusScale k X ^ 410 := by
  let Q := radiusScale k X
  have qp : 1 ≤ Q := by unfold Q; linarith only [reg.scale_large]
  have l : 2 * (cutoff k X : ℝ) + 1 ≤ 5 * Q ^ 201 := by
    have cut : (cutoff k X : ℝ) ≤ 2 * Q ^ 201 := cutoff_bound reg
    linarith only [cut, one_le_pow₀ qp (n := 201)]
  have p := pow_le_pow_left₀ (by positivity) l 2
  rw [mul_pow, ← pow_mul] at p
  have big : 82 ≤ Q ^ 8 := (by unfold Q; linarith only [reg.scale_large] : 82 ≤ Q).trans
    (le_self_pow₀ qp (by decide))
  have eq : radiusScale k X ^ 410 = Q ^ 402 * Q ^ 8 := pow_add Q 402 8
  rw [eq]
  rw [show 201 * 2 = (402 : ℕ) by decide] at p
  linarith only [p, one_le_pow₀ qp (n := 402),
    mul_le_mul_of_nonneg_left big (zero_le_one.trans (one_le_pow₀ qp (n := 402)))]

end BabaiDiameter.LogLog.Window.Prefix
