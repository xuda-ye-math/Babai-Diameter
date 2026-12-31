import BabaiDiameter.Models.Volume

/-! The three finite grids used for simultaneous selection. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real
noncomputable def halvings (k X : ℝ) : ℕ := ⌊k*log X/100⌋₊
noncomputable def weight (m : ℕ) : ℝ := 1 / 2^m

theorem weight_pos (m : ℕ) : 0 < weight m := by unfold weight; positivity

theorem weight_le (m : ℕ) : weight m ≤ 1 :=
  one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    |>.trans_eq (one_div_one)

theorem weight_succ (m : ℕ) : weight (m+1) = weight m / 2 := by
  rw [weight,weight,pow_succ,div_mul_eq_div_div]

namespace Regime
variable {k X : ℝ} (h : Regime k X)
include h

theorem cubic : X^2 ≤ X^3 := pow_le_pow_right₀ h.xpos (by decide)

theorem halving_count : k * log X / 200 ≤ (halvings k X : ℝ) := by
  unfold halvings
  linarith only [h.parameter_bounds.1,h.log_high,Nat.lt_floor_add_one (k*log X/100)]

theorem depth_count : √k * log X ≤ (commutatorDepth k X : ℝ) := by
  have kp : 0 ≤ k := by linarith [h.lower]
  unfold commutatorDepth
  apply le_trans _ (Nat.le_ceil _)
  rw [mul_assoc,← sq,sqrt_mul kp,sqrt_sq h.log_pos.le]

theorem weight_lower {m : ℕ} (hm : m ≤ halvings k X) :
    exp (-(k * log X / 100)) ≤ weight m := by
  have up := h.parameter_positive
  have le : (m:ℝ) ≤ k*log X/100 :=
    (Nat.cast_le.mpr hm).trans (Nat.floor_le (by positivity : 0 ≤ k*log X/100))
  rw [weight, exp_neg,one_div,inv_le_inv₀ (exp_pos _) (by positivity),
    ← log_le_iff_le_exp (by positivity),log_pow]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [log_two_lt_d9] : log 2 ≤ 1)).trans le

end Regime
end BabaiDiameter
