import BabaiDiameter.Models.Merge
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Quadratic improvement for a single projection, followed by an arbitrary
number of commutators with short conjugates. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Vtlean.NonVN Real
open scoped Matrix.Norms.L2Operator commutatorElement

noncomputable def shrinkBound (L : ℝ) (j : ℕ) : ℝ :=
  exp (-((2:ℝ)^j)) / 4 + 48 * L

theorem shrink_step {L : ℝ} (lp : 0 ≤ L) (ls : L ≤ 1/384) (j : ℕ) :
    2 * shrinkBound L j ^ 2 + 24 * L ≤ shrinkBound L (j+1) := by
  unfold shrinkBound
  rw [pow_succ (2:ℝ) j, mul_two, neg_add, exp_add]
  nlinarith only [sq_nonneg (exp (-((2:ℝ)^j)) / 4 - 48 * L),
    mul_le_mul_of_nonneg_right ls lp]

theorem shrink_start {L : ℝ} (lp : 0 ≤ L) : 1 / 10000 + L ≤ shrinkBound L 0 := by
  unfold shrinkBound
  rw [pow_zero, exp_neg]
  have low := one_div_le_one_div_of_le (exp_pos 1) exp_one_lt_three.le
  simp only [one_div] at low
  linarith only [low,lp]

theorem mergeRadius_pos {H R : ℝ} (hp : 0 ≤ H) (rp : 0 ≤ R) (j : ℕ) :
    0 ≤ mergeRadius H R j :=
  le_trans (by simpa [mergeRadius] using rp : 0 ≤ mergeRadius H R 0)
    (mergeRadius_mono hp rp (Nat.zero_le j))

end BabaiDiameter
