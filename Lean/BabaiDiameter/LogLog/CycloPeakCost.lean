import BabaiDiameter.LogLog.CycloJordan

/-! The numerical cost of extracting the final power in a block. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Cyclo
variable {D h c : ℕ} {Y δ Z : ℝ}

theorem peak_factor (d2 : 2 ≤ D) (hh : 1 ≤ h) (hle : h ≤ D) (cle : c ≤ D^(30*h)) :
    3*D*c*(h-1).factorial ≤ D^(31*h+2) := by
  have d : 3 ≤ D^2 := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_left d2 _)
  have f := (Nat.factorial_le_pow (h-1)).trans (Nat.pow_le_pow_left
    (show h-1 ≤ D by omega) (h-1))
  calc
    _ ≤ D^2 * D * D^(30*h) * D^(h-1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right D d) cle) f
    _ = D^(31*h+2) := by rw [← pow_succ,← pow_add,← pow_add]; congr 1; omega

theorem peak_cost (d2 : 2 ≤ D) (small : (D:ℝ)^1000 ≤ Y)
    (hh : 1 ≤ h) (hle : h ≤ D) (cle : c ≤ D^(30*h)) :
    3*(D:ℝ)*c*(h-1).factorial ≤
      (if h = 1 then (D:ℝ)^34 else (Y^(4*(h-1)))⁻¹) * Y^(5*(h-1)) := by
  have hi : 3*(D:ℝ)*c*(h-1).factorial ≤ (D:ℝ)^(31*h+2) := by
    exact_mod_cast peak_factor d2 hh hle cle
  have dp : (1:ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  apply hi.trans
  split
  · rename_i e
    subst h
    rw [Nat.sub_self,mul_zero,pow_zero,mul_one ((D:ℝ)^34)]
    exact pow_le_pow_right₀ dp (by decide : 31*1+2 ≤ 34)
  · have yp : 0 < Y := lt_of_lt_of_le (by positivity) small
    have e : (Y^(4*(h-1)))⁻¹ * Y^(5*(h-1)) = Y^(h-1) := by
      rw [show 5*(h-1) = 4*(h-1) + (h-1) by omega,pow_add,inv_mul_cancel_left₀ (by positivity)]
    rw [e]
    refine (pow_le_pow_right₀ dp (show 31*h+2 ≤ 1000*(h-1) by omega)).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) small _

theorem peak_conclude (d2 : 2 ≤ D) (large : 10^10 ≤ Y)
    (small : (D:ℝ)^1000 ≤ Y) (pos : 0 ≤ δ)
    (hh : 1 ≤ h) (hle : h ≤ D) (cle : c ≤ D^(30*h))
    (bound : Z * Y^(5*(h-1)) ≤ 3*(D:ℝ)*c*(h-1).factorial * δ) :
    Z ≤ (if h = 1 then (D:ℝ)^34 else (Y^(4*(h-1)))⁻¹) * δ := by
  have yp : 0 < Y := by linarith only [large]
  apply (mul_le_mul_iff_left₀ (show 0 < Y^(5*(h-1)) by positivity)).mp
  exact bound.trans (by
    rw [mul_right_comm _ δ]
    exact mul_le_mul_of_nonneg_right (peak_cost d2 small hh hle cle) pos)

end BabaiDiameter.LogLog.Cyclo
