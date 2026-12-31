import BabaiDiameter.LogLog.CycloDifference
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Basic.Complex.Basic

/-! A short positive word simultaneously detects the full scalar order and
the last nonvanishing power in the commuting logarithm family. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog

namespace Cyclo
variable {D h : ℕ} {Y : ℝ}

theorem order_size (d2 : 2 ≤ D) : 2*D^2 ≤ D^3 := by
  rw [show D^3 = D*D^2 by ring]
  exact Nat.mul_le_mul_right _ d2

theorem witness_room (d2 : 2 ≤ D) (large : 10^10 ≤ Y) (small : (D:ℝ)^1000 ≤ Y)
    (dim : (h:ℝ) ≤ 2*Y) : (↑((2*D^2)^2 + 2*D^2*(h-1):ℕ):ℝ) ≤ Y^5 := by
  have d : (1:ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have y : 1 ≤ Y := by linarith only [large]
  have j : (↑(2*D^2:ℕ):ℝ) ≤ Y := (Nat.cast_le.mpr (order_size d2)).trans (by
    rw [Nat.cast_pow]
    exact (pow_le_pow_right₀ d (by decide : 3 ≤ 1000)).trans small)
  have h1 : (↑(h-1):ℝ) ≤ 2*Y := (Nat.cast_le.mpr (Nat.sub_le ..)).trans dim
  have y3 : 3 ≤ Y^3 := (show 3 ≤ Y by linarith only [large]).trans (le_self_pow₀ y (by decide))
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_mul (2*D^2) (h-1)]
  refine (add_le_add (pow_le_pow_left₀ (Nat.cast_nonneg _) j 2)
    (mul_le_mul j h1 (Nat.cast_nonneg _) (by positivity))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right y3 (sq_nonneg Y)]

theorem witness_length (d2 : 2 ≤ D) (hd : h ≤ D) :
    (2*D^2)^2 + 2*D^2*(h-1) ≤ D^10 := by
  have dp : 0 < D := by omega
  have j := order_size d2
  calc
    _ ≤ (D^3)^2 + D^3 * D := Nat.add_le_add
      (Nat.pow_le_pow_left j 2) (Nat.mul_le_mul j (by omega))
    _ ≤ D^6 + D^6 := by
      rw [← pow_mul,← pow_succ]
      exact Nat.add_le_add le_rfl (Nat.pow_le_pow_right dp (by decide))
    _ ≤ D^7 := by rw [← two_mul,pow_succ' D 6]; exact Nat.mul_le_mul_right _ d2
    _ ≤ D^10 := Nat.pow_le_pow_right dp (by decide)

end Cyclo

end BabaiDiameter.LogLog
