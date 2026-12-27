import BabaiDiameter.Foundations.Balls

/-! A multiplicative grid with enough steps to beat logarithmic volume growth. -/
set_option autoImplicit false
namespace BabaiDiameter.ShortClass
open Module Real Finset
open scoped commutatorElement

theorem quadratic (n : ℕ) : ((n:ℝ)+30)^2 ≤ 900*(11/10:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ _ n]
    nlinarith only [ih,Nat.cast_nonneg (α:=ℝ) n,sq_nonneg (n:ℝ)]

theorem grid_size {X : ℝ} (px : 0 < X) (high : 10^10 ≤ log X) :
    ∃ n : ℕ, (20:ℝ)^n ≤ X ∧ log X < (11/10:ℝ)^n := by
  let n := ⌊log X / 100⌋₊
  have lo : log X / 100 < (n:ℝ) + 1 := Nat.lt_floor_add_one _
  have hi : (n:ℝ) ≤ log X / 100 := Nat.floor_le (by linarith)
  refine ⟨n,?_,?_⟩
  · rw [← log_le_log_iff (by positivity) px,log_pow]
    linarith only [hi,high,mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<20)) (Nat.cast_nonneg (α:=ℝ) n)]
  · have a : (log X/100)^2 ≤ ((n:ℝ)+30)^2 := by
      apply pow_le_pow_left₀ <;> linarith
    linarith only [a,quadratic n,mul_le_mul_of_nonneg_right high
      (by linarith only [high] : 0 ≤ log X),high]


end BabaiDiameter.ShortClass
