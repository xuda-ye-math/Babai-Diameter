import BabaiDiameter.Dimension.Models

/-! A single extra power of the main scale pays for all contractions. -/
set_option autoImplicit false
namespace BabaiDiameter.Motion
open Real
variable {k X : ℝ} {n d : ℕ}

theorem expansion (n : ℕ) : 100*(n:ℝ)^2 ≤ 4^(n+4) := by
  have low : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg _) low 2
  rw [pow_right_comm (2:ℝ) n 2,show (2:ℝ)^2 = 4 by norm_num] at sq
  rw [pow_add]
  linarith only [sq,show 0 ≤ (4:ℝ)^n by positivity]

variable (h : Regime k X)
include h

theorem size (small : (d:ℝ) ≤ X^2) :
    40000*√(d:ℝ) < 2^witnessDepth X := by
  have le := sqrt_le_iff.mpr ⟨h.positive.le,small⟩
  have hi : 40000 < X^2 := by nlinarith only [h.large]
  apply lt_of_lt_of_le _ h.depth_lower
  rw [pow_succ X 2]
  exact (mul_le_mul_of_nonneg_left le (by norm_num : 0 ≤ (40000:ℝ))).trans_lt
    (mul_lt_mul_of_pos_right hi h.positive)

theorem fit (kn : 13*((n:ℝ)+4) ≤ k) :
    (100*(n:ℝ)^2)^witnessDepth X * radiusScale k X^33 ≤ radiusScale k X^40 := by
  have step := pow_le_pow_left₀ (by positivity) (expansion n) (witnessDepth X)
  rw [pow_right_comm] at step
  have le := step.trans (pow_le_pow_left₀ (by positivity) h.depth_upper (n+4))
  rw [← pow_mul] at le
  have hi := le.trans (h.dominates (by push_cast; exact kn))
  have a : 1 ≤ radiusScale k X := by linarith only [h.scale_large]
  apply (mul_le_mul_of_nonneg_right hi (pow_nonneg (zero_le_one.trans a) 33)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ a (by decide)

theorem fine : 1/radiusScale k X^9 ≤ 1/10^51 := by
  apply (h.precision (n:=3) (by decide)).trans
  apply one_div_le_one_div_of_le (by norm_num)
  exact le_trans (by norm_num : (10:ℝ)^51 ≤ (10^20)^3)
    (pow_le_pow_left₀ (by norm_num) h.large _)

theorem precise (kn : 13*((n:ℝ)+4) ≤ k) (small : (d:ℝ) ≤ X^2) :
    100*n^2*(1/radiusScale k X^9)*√(d:ℝ) ≤ 1/10^9 := by
  have xp := h.positive
  have le := sqrt_le_iff.mpr ⟨xp.le,small⟩
  have nn : (n:ℝ) ≤ X := by linarith only [kn,h.big,log_le_self xp.le,Nat.cast_nonneg (α:=ℝ) n]
  calc
    _ ≤ 100*X^2*(1/X^4)*X := by
      have q : 0 < radiusScale k X := by linarith only [h.scale_large]
      gcongr 100*?_ ^ 2 * ?_ * ?_
      exact h.precision (n:=4) (by decide)
    _ = 100/X := by field_simp
    _ ≤ _ := by rw [div_le_div_iff₀ xp (by norm_num)]; linarith only [h.large]

end BabaiDiameter.Motion
