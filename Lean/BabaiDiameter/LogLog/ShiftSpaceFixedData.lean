import BabaiDiameter.LogLog.ShiftSpace

/-! Quantitative data for a fixed element in the shift action. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Fixed
open ShiftSpace Polynomial Real

abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℚ
abbrev Vec (k : ℕ) := Fin k → ℂ

structure Data (M I : Type) [AddCommGroup M] [DecidableEq I] extends Input M I where
  D : ℕ
  largeZ : 10 ^ 10 ≤ Z
  low : 2 ≤ D
  slow : D ^ 1000 ≤ Z
  tol : ρ = (Z : ℝ)⁻¹ ^ 40
  short : M → ℝ
  short0 : short 0 = 0
  sub : ∀ x y, short (x + y) ≤ short x + short y
  tr : ∀ u : FreeGroup I, len u ≤ Z ^ 5 → ∀ x, short (a u x) ≤ short x + 4 * (Z : ℝ) ^ 21
  test : ∀ x, (∀ χ ∈ P, ‖χ x‖ < 1 / 8) → short x ≤ (Z : ℝ) ^ 276
  rel : ∀ b : FreeGroup I, len b ≤ Z ^ 5 →
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree ≤ D ∧ (∀ j, |f.coeff j| ≤ 1) ∧
      ∀ x ∈ X₀, ∑ j ∈ Finset.range (f.natDegree + 1), f.coeff j • a (b ^ j) x = 0

namespace Data
variable {M I : Type} [AddCommGroup M] [DecidableEq I] (d : Data M I)

theorem zp : 0 < d.Z := by have := d.large; omega
theorem rz : 100 ≤ (d.Z : ℝ) := by exact_mod_cast d.large
theorem rp : 0 < (d.Z : ℝ) := Nat.cast_pos.mpr d.zp

theorem slow_pow {m : ℕ} (hm : m ≤ 1000) : d.D ^ m ≤ d.Z :=
  (pow_le_pow_right₀ ((by decide : 1 ≤ 2).trans d.low) hm).trans d.slow

theorem dle : d.D ≤ d.Z := by simpa only [pow_one] using d.slow_pow (m := 1) (by decide)

theorem power_bound {n : ℕ} (h : n ≤ 2 * d.D ^ 2) : n ^ 100 ≤ d.Z := by
  have le : n ≤ d.D ^ 3 := h.trans (by
    rw [pow_succ' d.D 2]
    exact Nat.mul_le_mul_right _ d.low)
  exact (Nat.pow_le_pow_left le _).trans
    (by rw [← pow_mul]; exact d.slow_pow (by decide))

theorem projection_size : 10 * d.D ^ 6 * d.D ^ 10 ≤ 2 * d.Z ^ 77 := by
  have c : 10 ≤ d.D ^ 4 :=
    (by decide : 10 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left d.low _)
  calc
    _ ≤ d.D ^ 4 * d.D ^ 6 * d.D ^ 10 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ c)
    _ ≤ d.Z := by rw [← pow_add, ← pow_add]; exact d.slow_pow (by decide)
    _ ≤ d.Z ^ 77 := Nat.le_self_pow (by decide) _
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)

theorem translated_cost :
    (d.Z : ℝ) ^ 2 * ((d.Z : ℝ) ^ 276 + 4 * (d.Z : ℝ) ^ 21) ≤ (d.Z : ℝ) ^ 280 := by
  have high := d.rz
  have le : (d.Z : ℝ) ^ 21 ≤ (d.Z : ℝ) ^ 276 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  have low : (5 : ℝ) ≤ (d.Z : ℝ) ^ 2 := by nlinarith
  calc
    _ ≤ (d.Z : ℝ) ^ 2 * (5 * (d.Z : ℝ) ^ 276) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ ≤ (d.Z : ℝ) ^ 2 * ((d.Z : ℝ) ^ 2 * (d.Z : ℝ) ^ 276) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right low (by positivity)) (sq_nonneg _)
    _ = _ := by rw [← pow_add, ← pow_add]

theorem error : (d.Z : ℝ) ^ 2 * ((d.D : ℝ) ^ 34 * d.ρ) < 1 / 8 := by
  have z := d.rz
  have p := d.rp
  have le : (d.D : ℝ) ^ 34 ≤ (d.Z : ℝ) := by exact_mod_cast d.slow_pow (m := 34) (by decide)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right le d.pos.le)
    (sq_nonneg (d.Z : ℝ))).trans_lt
  rw [← mul_assoc, ← pow_succ, d.tol, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  have lt : (d.Z : ℝ) ^ 3 * 8 < (d.Z : ℝ) ^ 4 := by
    rw [pow_succ _ 3]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have le' : (d.Z : ℝ) ^ 4 ≤ (d.Z : ℝ) ^ 40 := pow_le_pow_right₀ (by linarith) (by decide)
  linarith

theorem peak_small : (d.D : ℝ) ^ 34 * d.ρ < 1 / 8 := by
  have z := d.rz
  exact (le_mul_of_one_le_left (mul_nonneg (by positivity) d.pos.le)
    (by nlinarith : 1 ≤ (d.Z : ℝ) ^ 2)).trans_lt d.error

end Data
end BabaiDiameter.LogLog.Fixed
