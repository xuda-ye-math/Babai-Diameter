import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Denominator and numerator estimates for coordinates in a rational row basis. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.ShiftSpace
open Matrix Real
variable {n D : ℕ} {A : Matrix (Fin n) (Fin n) ℚ}

theorem det_lower (dp : 0 < D) (ha : A.det ≠ 0)
    (integral : ∀ i j, ∃ z : ℤ, (D : ℚ) * A i j = z) :
    (1 : ℝ) ≤ |(A.det : ℝ)| * (D : ℝ) ^ n := by
  choose z hz using integral
  let C : Matrix (Fin n) (Fin n) ℤ := of z
  have eq : (C.det : ℚ) = (D : ℚ) ^ n * A.det := by
    have t : C.map (fun a => (a : ℚ)) = (D : ℚ) • A :=
      Matrix.ext fun i j => (hz i j).symm
    rw [Int.cast_det, t, det_smul, Fintype.card_fin]
  have nz : C.det ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at eq
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr dp.ne')) ha eq.symm
  have low : (1 : ℚ) ≤ |(C.det : ℚ)| := by exact_mod_cast Int.one_le_abs nz
  rw [eq, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _), mul_comm] at low
  exact_mod_cast low

theorem det_upper (h : ∀ i j, |(A i j : ℝ)| ≤ 1) :
    |(A.det : ℝ)| ≤ (n.factorial : ℝ) := by
  rw [Rat.cast_det]
  have t := Matrix.det_le (A := A.map (fun a => (a : ℝ))) (abv := AbsoluteValue.abs)
    (x := 1) h
  simpa only [AbsoluteValue.abs_apply, Fintype.card_fin, one_pow, nsmul_eq_mul, mul_one] using t

theorem cramer_bound (dp : 0 < D) (ha : A.det ≠ 0)
    (integral : ∀ i j, ∃ z : ℤ, (D : ℚ) * A i j = z)
    (small : ∀ i j, |(A i j : ℝ)| ≤ 1) {c v : Fin n → ℚ} (eq : c ᵥ* A = v)
    (short : ∀ j, |(v j : ℝ)| ≤ 1) (i : Fin n) :
    |(c i : ℝ)| ≤ (n.factorial : ℝ) * (D : ℝ) ^ n := by
  have sz : ∀ k j, |(A.updateRow i v k j : ℝ)| ≤ 1 := by
    intro k j
    by_cases e : k = i
    · rw [e, updateRow_self]
      exact short j
    rw [updateRow_ne e]
    exact small k j
  have high := det_upper sz
  have et := A.det_updateRow_sum i c
  rw [← vecMul_eq_sum, eq, smul_eq_mul] at et
  rw [et, Rat.cast_mul, abs_mul] at high
  apply (le_mul_of_one_le_right (abs_nonneg _) (det_lower dp ha integral)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right high (by positivity)

theorem cramer_cost {Z : ℕ} (hn : n ≤ 2 * Z) (dp : 0 < D)
    (size : log D ≤ (Z : ℝ)) :
    (n.factorial : ℝ) * (D : ℝ) ^ n ≤ exp (20 * (Z : ℝ) ^ 2) := by
  have h : (n : ℝ) ≤ 2 * Z := by exact_mod_cast hn
  have t : log (n.factorial : ℝ) ≤ (n : ℝ) * n := by
    have le := (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (Nat.le_succ n) n)
    have a := log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos n)) (Nat.cast_le.mpr le)
    rw [Nat.cast_pow, log_pow, Nat.cast_succ] at a
    exact a.trans (mul_le_mul_of_nonneg_left
      ((log_le_sub_one_of_pos (by positivity)).trans (by linarith)) (Nat.cast_nonneg _))
  have p : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_mul p.ne' (by positivity), log_pow]
  nlinarith [mul_le_mul_of_nonneg_left size (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg Z), pow_le_pow_left₀ (Nat.cast_nonneg n) h 2]

end BabaiDiameter.LogLog.ShiftSpace
