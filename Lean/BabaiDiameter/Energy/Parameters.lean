import BabaiDiameter.Models.Volume

/-! The three finite grids used for simultaneous selection. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real
noncomputable def gridSize (X : ℝ) : ℕ := ⌊X^5/4⌋₊
noncomputable def halvings (k X : ℝ) : ℕ := ⌊k*log X/100⌋₊
noncomputable def gridCap (X : ℝ) (j : ℕ) := ((j:ℝ)+2)*X^3
noncomputable def gridCenter (X : ℝ) (j : ℕ) := 1/5 - (j:ℝ)/X^6
noncomputable def weight (m : ℕ) : ℝ := 1 / 2^m

theorem weight_pos (m : ℕ) : 0 < weight m := by unfold weight; positivity

theorem weight_le (m : ℕ) : weight m ≤ 1 :=
  one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    |>.trans_eq (one_div_one)

theorem weight_succ (m : ℕ) : weight (m+1) = weight m / 2 := by
  rw [weight,weight,pow_succ,div_mul_eq_div_div]

theorem gridCap_succ (X : ℝ) (j : ℕ) : gridCap X (j+1) = gridCap X j + X^3 := by
  rw [gridCap,gridCap,Nat.cast_succ]
  ring

theorem gridCenter_succ (X : ℝ) (j : ℕ) : gridCenter X (j+1) = gridCenter X j - 1/X^6 := by
  rw [gridCenter,gridCenter,Nat.cast_succ]
  ring

namespace Regime
variable {k X : ℝ} (h : Regime k X)
include h

theorem cubic : X^2 ≤ X^3 := pow_le_pow_right₀ h.xpos (by decide)

theorem grid_count : X^4 ≤ (gridSize X : ℝ) := by
  have hi : 8 ≤ X := by linarith [h.large]
  have lo : (1:ℝ) ≤ X^4 := one_le_pow₀ h.xpos
  unfold gridSize
  linarith only [Nat.lt_floor_add_one (X^5/4),lo,
    mul_le_mul_of_nonneg_right hi (zero_le_one.trans lo)]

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

theorem grid_index {j : ℕ} (hj : j ≤ gridSize X + 1) : (j:ℝ) + 2 ≤ X^5 / 2 := by
  have xp := h.positive
  have le := Nat.cast_le (α := ℝ) |>.mpr hj
  rw [gridSize,Nat.cast_succ] at le
  have hi := h.large.trans (le_self_pow₀ h.xpos (by decide : 5 ≠ 0))
  linarith only [hi,le,Nat.floor_le (by positivity : 0 ≤ X^5/4)]

theorem grid_cap_bounds {j : ℕ} (hj : j ≤ gridSize X + 1) :
    2 * X^3 ≤ gridCap X j ∧ gridCap X j ≤ X^8/2 := by
  have xp := h.positive
  unfold gridCap
  exact ⟨mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity),
    (mul_le_mul_of_nonneg_right (h.grid_index hj) (by positivity : 0 ≤ X^3)).trans_eq (by ring)⟩

theorem grid_center_bounds {j : ℕ} (hj : j ≤ gridSize X + 1) :
    1/8 ≤ gridCenter X j ∧ gridCenter X j ≤ 1/5 := by
  have xp := h.positive
  unfold gridCenter
  refine ⟨?_, sub_le_self _ (by positivity)⟩
  have le : (j:ℝ) / X^6 ≤ 1/20 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [h.grid_index hj, mul_le_mul_of_nonneg_right
      (by linarith [h.large] : 10 ≤ X) (by positivity : 0 ≤ X^5)]
  linarith

theorem usable_grid {j : ℕ} (hj : j ≤ gridSize X + 1) :
    X^2 ≤ gridCap X j ∧ gridCap X j ≤ X^8 ∧
    0 ≤ gridCenter X j ∧ gridCenter X j ≤ 1/4 := by
  obtain ⟨bl,bu⟩ := h.grid_cap_bounds hj
  obtain ⟨cl,cu⟩ := h.grid_center_bounds hj
  exact ⟨by linarith [h.cubic,sq_nonneg X], by linarith [show 0 ≤ X^8 by positivity],
    by linarith, by linarith⟩

end Regime
end BabaiDiameter
