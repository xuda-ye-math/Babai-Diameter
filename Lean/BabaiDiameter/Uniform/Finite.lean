import BabaiDiameter.Uniform.Bounds

/-! Finite lists of candidates require no uniform structural information. -/
set_option autoImplicit false
namespace BabaiDiameter.Uniform
open FactorAction Real
variable {G H : Type*} [Group G] [Group H] {C D : ℝ} {b a n f p q d : ℕ}

theorem log_degree (dp : 0 < d) : 1/2 ≤ log (2*d) :=
  Vtlean.NonVN.half_le_log_two.trans (log_le_log (by norm_num)
    (le_mul_of_one_le_right (by norm_num) (by exact_mod_cast dp)))

theorem short_outer [Finite G] (h : (inn G).index ≤ b) : Outer G b := by
  have t := h.trans (Nat.lt_two_pow_self (n := b)).le
  apply le_trans _ (pow_le_pow_left₀ (by norm_num) (base G) b)
  exact_mod_cast t

theorem short_degree (h : 4 * (Nat.card G : ℝ) ≤ C) : Degree G C := by
  intro d dp _
  calc
    _ ≤ (Nat.card G : ℝ) := log_le_self (by positivity)
    _ ≤ 4 * Nat.card G * log (2*d)^2 := by
      have s := pow_le_pow_left₀ (by norm_num) (log_degree dp) 2
      nlinarith only [mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α:=ℝ) (Nat.card G))]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg _)

theorem fixed [Finite G] (h : 4 * (Nat.card G : ℝ) ≤ C) (le : (inn G).index ≤ b) :
    Bounds G C b := ⟨short_outer le,short_degree h⟩

end BabaiDiameter.Uniform
