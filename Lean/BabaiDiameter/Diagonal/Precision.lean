import BabaiDiameter.Diagonal.Basis

/-! Power bounds for perturbations and dimension losses in local matrix models. -/
set_option autoImplicit false
namespace BabaiDiameter.Diagonal
open Matrix
open scoped ComplexConjugate
variable {I J K α : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {a b D τ ε : ℝ}

noncomputable def tiny (Y : ℝ) (n : ℕ) := 1 / Y^n

variable {Y c t : ℝ} {m n : ℕ}

theorem tiny_mul (Y : ℝ) (m n : ℕ) : tiny Y m * tiny Y n = tiny Y (m+n) := by
  rw [tiny,tiny,tiny,div_mul_div_comm,one_mul,pow_add]

theorem tiny_sq (Y : ℝ) (n : ℕ) : tiny Y n ^ 2 = tiny Y (n+n) := by
  rw [sq,tiny_mul]

variable (h : 1 ≤ Y)
include h

theorem positive (n : ℕ) : 0 < tiny Y n := by
  have y : 0 < Y := by linarith
  unfold tiny
  positivity

theorem tiny_le (le : m ≤ n) : tiny Y n ≤ tiny Y m :=
  one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le h) _) (pow_le_pow_right₀ h le)

theorem absorb (hc : c ≤ Y) (le : m < n) : c * tiny Y n ≤ tiny Y m := by
  apply (mul_le_mul_of_nonneg_right hc (positive h n).le).trans
  apply (mul_le_mul_of_nonneg_left (tiny_le h le) (zero_le_one.trans h)).trans
  rw [tiny,tiny,pow_succ',← mul_div_assoc,mul_div_mul_left _
    _ (zero_lt_one.trans_le h).ne']

theorem absorb_pow {j : ℕ} (hc : c ≤ Y^j) (le : m+j ≤ n) : c * tiny Y n ≤ tiny Y m := by
  apply (mul_le_mul_of_nonneg_right hc (positive h n).le).trans
  apply (mul_le_mul_of_nonneg_left (tiny_le h le) (pow_nonneg (zero_le_one.trans h) j)).trans
  rw [tiny,tiny,add_comm m j,pow_add,← mul_div_assoc,mul_div_mul_left _ _
    (pow_pos (zero_lt_one.trans_le h) _).ne']

theorem tiny_one (p : 0 < n) : tiny Y n ≤ 1/Y := by
  simpa only [tiny,pow_one] using tiny_le h p

theorem budget {u v : ℝ} (large : 2 ≤ Y) (hu : u ≤ tiny Y (n+1)) (hv : v ≤ tiny Y (n+1)) :
    u + v ≤ tiny Y n :=
  (add_le_add hu hv).trans (by rw [← two_mul]; exact absorb h large (Nat.lt_succ_self _))

attribute [irreducible] tiny

end BabaiDiameter.Diagonal
