import BabaiDiameter.Models.Shrink
import BabaiDiameter.Reduction.Window

/-! Explicit lengths for the witness construction. The common preparatory depth
dominates both the improvement depth and the height of the merging tree. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real Vtlean.NonVN

structure Regime (k X : ℝ) : Prop where
  lower : 10^20 ≤ k
  big : k < log X
  xpos : 1 ≤ X

theorem Critical.regime {G : Type*} [Group G] [Fintype G] {k X : ℝ} {S : Finset G}
    {v : G → ℝ} (h : Critical k X S v) : Regime k X := ⟨h.lower,h.big,h.xpos⟩

noncomputable def witnessDepth (X : ℝ) : ℕ := ⌈6 * log X⌉₊ + 1

noncomputable def commutatorDepth (k X : ℝ) : ℕ := ⌈√((k * log X) * log X)⌉₊

namespace Regime
variable {k X : ℝ} (h : Regime k X)
include h

theorem log_high : 10^20 ≤ log X := h.lower.trans h.big.le

theorem large : 10^20 ≤ X := h.log_high.trans (log_le_self (by linarith [h.xpos]))

theorem positive : 0 < X := zero_lt_one.trans_le h.xpos

theorem log_pos : 0 < log X := by linarith [h.log_high]

theorem parameter_bounds : 10^20 * log X ≤ k * log X ∧ k * log X ≤ X^2 := by
  refine ⟨mul_le_mul_of_nonneg_right h.lower h.log_pos.le, ?_⟩
  rw [sq]
  have xl := log_le_self h.positive.le
  exact mul_le_mul (h.big.le.trans xl) xl h.log_pos.le h.positive.le

theorem dominates {m : ℕ} (small : (m:ℝ) ≤ k) : X^m ≤ radiusScale k X := by
  rw [radiusScale, ← log_le_iff_le_exp (pow_pos h.positive _), log_pow]
  exact mul_le_mul_of_nonneg_right small h.log_pos.le

theorem dominates_fixed {m : ℕ} (small : m ≤ 10^20) : X^m ≤ radiusScale k X :=
  h.dominates (le_trans (by exact_mod_cast small) h.lower)

theorem scale_large : 10^20 ≤ radiusScale k X := by
  have d := h.dominates_fixed (show 1 ≤ 10^20 by norm_num)
  rw [pow_one] at d
  exact h.large.trans d

theorem depth_lower : X^3 ≤ (2:ℝ)^witnessDepth X := by
  have xp := h.positive
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow, Nat.cast_ofNat]
  have le : 6 * log X ≤ (witnessDepth X : ℝ) := by
    rw [witnessDepth, Nat.cast_succ]
    linarith [Nat.le_ceil (6 * log X)]
  linarith only [le, mul_le_mul_of_nonneg_left half_le_log_two
    (Nat.cast_nonneg (α := ℝ) (witnessDepth X))]

theorem depth_card : ⌈2 * X⌉₊ ≤ 2^witnessDepth X := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow, Nat.cast_ofNat]
  have xp := h.positive
  have le : 2 ≤ X^2 := by nlinarith [h.large]
  exact (mul_le_mul_of_nonneg_right le xp.le).trans ((pow_succ X 2).symm.le.trans h.depth_lower)

theorem depth_scale : 4 * (k * log X) ≤ (2:ℝ)^witnessDepth X := by
  have hi : 4 ≤ X := by linarith [h.large]
  calc
    _ ≤ 4 * X^2 := by gcongr; exact h.parameter_bounds.2
    _ ≤ X^3 := by rw [pow_succ' X 2]; exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
    _ ≤ _ := h.depth_lower

theorem depth_upper : (4:ℝ)^witnessDepth X ≤ X^13 := by
  have xp := h.positive
  have lx := h.log_pos
  have upper : (witnessDepth X : ℝ) ≤ 6 * log X + 2 := by
    rw [witnessDepth, Nat.cast_succ]
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 6 * log X)]
  have lf : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow, Nat.cast_ofNat]
    linarith [log_two_lt_d9]
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow, Nat.cast_ofNat]
  linarith only [upper,h.log_high,mul_le_mul_of_nonneg_left lf
    (Nat.cast_nonneg (α := ℝ) (witnessDepth X))]

theorem commutator_upper : (4:ℝ)^commutatorDepth k X ≤ radiusScale k X := by
  have lp := h.log_pos
  have kp : 0 < k := by linarith [h.lower]
  have uu : 16 * log X ≤ k * log X :=
    mul_le_mul_of_nonneg_right (by linarith [h.lower]) lp.le
  have sq : √((k * log X) * log X) ≤ k * log X / 4 := by
    rw [sqrt_le_iff]
    exact ⟨by positivity, by nlinarith only [mul_le_mul_of_nonneg_left uu (by positivity : 0 ≤ k * log X)]⟩
  have ceil := Nat.ceil_lt_add_one (sqrt_nonneg ((k * log X) * log X))
  have bound : 4 * (commutatorDepth k X : ℝ) ≤ k * log X + 4 := by
    unfold commutatorDepth
    linarith only [sq,ceil]
  have lf : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow, Nat.cast_ofNat]
    linarith [log_two_lt_d9]
  rw [radiusScale, ← log_le_iff_le_exp (by positivity), log_pow]
  linarith only [bound, h.log_high, uu, mul_le_mul_of_nonneg_left lf
    (Nat.cast_nonneg (α := ℝ) (commutatorDepth k X))]

end Regime
end BabaiDiameter
