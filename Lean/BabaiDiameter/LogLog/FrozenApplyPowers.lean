import BabaiDiameter.LogLog.FrozenApplyDepth

/-! Symbolic exponents keep the two large powers of the envelope unevaluated. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Freezing
open Vtlean.NonVN Real
open scoped Classical

variable {s : Scales} {R Z n k : ℕ}

structure Exponents (s : Scales) (n k : ℕ) : Prop where
  low : 10^251 ≤ (n:ℝ)
  high : (n:ℝ) ≤ 10^252
  ratio : n*4000 ≤ k
  room : ((k*600+6:ℕ):ℝ) ≤ s.q

theorem exponents (large : 10^600 ≤ s.q) : ∃ n k : ℕ, Exponents s n k := by
  refine ⟨10^252,10^252*10^5,?_,?_,?_,?_⟩
  · rw [Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  · rw [Nat.cast_pow,Nat.cast_ofNat]
  · exact Nat.mul_le_mul_left _ (by norm_num)
  · push_cast
    apply le_trans _ large
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10)
      (by decide : 261 ≤ 600))
    rw [show (261:ℕ) = 252+9 by decide,pow_add]
    linarith only [one_le_pow₀ (n:=252) (by norm_num : (1:ℝ) ≤ 10)]

variable (e : Exponents s n k)
include e

theorem Exponents.large_n : 10^7 ≤ n := by
  have h := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 7 ≤ 251)).trans e.low
  exact_mod_cast h

theorem Exponents.large_k : 10^7 ≤ k :=
  e.large_n.trans ((Nat.le_mul_of_pos_right _ (by norm_num : 0 < 4000)).trans e.ratio)

theorem Exponents.dim_log :
    10^250*s.W ≤ log ((s.a.Y^n:ℕ):ℝ) ∧ log ((s.a.Y^n:ℕ):ℝ) ≤ 10^252*s.W := by
  rw [Nat.cast_pow,log_pow,s.logY,mul_left_comm,mul_comm s.W]
  constructor
  · apply mul_le_mul_of_nonneg_right _ s.Wp.le
    apply le_trans _ (mul_le_mul e.low log_two_gt_d9.le (by norm_num) (Nat.cast_nonneg _))
    norm_num
  · apply mul_le_mul_of_nonneg_right _ s.Wp.le
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith only [log_two_lt_d9])).trans e.high

theorem Exponents.dom (m : ℕ) (le : m ≤ 600) :
    (((s.a.Y^k:ℕ):ℝ)^m) ≤ (s.P:ℝ) := by
  rw [Nat.cast_pow,← pow_mul]
  exact s.Y_power ((Nat.cast_le.mpr ((Nat.mul_le_mul_left k le).trans
    (Nat.le_add_right _ _))).trans (e.room.trans s.q_le))

theorem Exponents.model_cost :
    ((s.a.Y^k:ℕ):ℝ)^600 * (s.short*s.W^3) ≤ (s.P:ℝ)^6 := by
  rw [Nat.cast_pow,← pow_mul,mul_left_comm]
  apply le_trans _ (s.generation_room e.room)
  rw [pow_add]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans s.short_one)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := pow_le_pow_left₀ s.Wp.le (W_le s) 3
  rw [← pow_mul] at h
  exact h

end BabaiDiameter.LogLog.Freezing
