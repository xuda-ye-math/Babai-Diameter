import BabaiDiameter.Layers.Order
import BabaiDiameter.Layers.Descent

/-! Budgets for soluble permutation groups, irreducible linear actions, and finite groups. -/
set_option autoImplicit false
namespace BabaiDiameter.Length
open Real Layers

noncomputable def allowance (n : ℕ) : ℕ := ⌊10^5 * log n⌋₊

noncomputable def total (x : ℝ) : ℕ := ⌊10^6 * (1+log (1+x))⌋₊

noncomputable def phase (x : ℝ) : ℕ := ⌊10^5 * log (1+2*x)⌋₊ + 1

noncomputable def rest (x : ℝ) : ℕ := ⌈2*log (1+2*x)⌉₊

theorem mono {n m : ℕ} (p : 0 < n) (le : n ≤ m) : allowance n ≤ allowance m :=
  Nat.floor_mono (mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr p)
    (Nat.cast_le.mpr le)) (by norm_num))

theorem product {n m : ℕ} (p : 0 < n) (q : 0 < m) :
    allowance n + allowance m ≤ allowance (n*m) := by
  have h : 0 ≤ log n := log_nonneg (by exact_mod_cast p)
  have k : 0 ≤ log m := log_nonneg (by exact_mod_cast q)
  unfold allowance
  rw [Nat.le_floor_iff (by
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    positivity),Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_add,mul_add]
  exact add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))

theorem phase_fit {n : ℕ} {x : ℝ} (p : 0 < n) (le : (n:ℝ) ≤ 1+2*x) :
    allowance n + 1 ≤ phase x :=
  Nat.add_le_add_right (Nat.floor_mono (mul_le_mul_of_nonneg_left
    (log_le_log (Nat.cast_pos.mpr p) le) (by norm_num))) _

end BabaiDiameter.Length
