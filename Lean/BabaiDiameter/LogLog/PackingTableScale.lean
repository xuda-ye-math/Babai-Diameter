import BabaiDiameter.LogLog.PackingTableData

/-! Control of the ceiling depth, tests and smoothing radius by the width. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real
open scoped ComplexOrder MatrixOrder Classical commutatorElement

namespace Tables

variable {s : Scales} (w : World s)

theorem price {x y : ℝ} (yp : 1 ≤ y) (xy : x+1 ≤ y) : x*y+1 ≤ y^2 := by
  linarith only [mul_le_mul_of_nonneg_right xy (zero_le_one.trans yp),yp]

include w

theorem width {j : ℕ} (le : j ≤ 600) : 10^j ≤ s.W :=
  (w.big le).trans (s.q_le.trans s.ℓ_le)

theorem count_upper : (s.count:ℝ)+1 ≤ s.W^2 := by
  have step (n : ℕ) : (10:ℝ)^n+1 ≤ 10^(n+1) := by
    rw [pow_succ]
    linarith only [one_le_pow₀ (n:=n) (by norm_num : (1:ℝ) ≤ 10)]
  have h : 10^501+1 ≤ s.W := (step 501).trans (width w (by decide))
  exact (add_le_add s.count_le le_rfl).trans (price s.W1 h)

theorem depth_upper : (depth s:ℝ)+1 ≤ s.W^2 := by
  have h : (depth s:ℝ) ≤ 10^60*s.ℓ+1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) s.ℓp.le)).le
  have e : 10^60+1+1 ≤ s.W := (by norm_num : (10:ℝ)^60+1+1 ≤ 10^70).trans
    (width w (by decide))
  have j := mul_le_mul_of_nonneg_left s.ℓ_le (by norm_num : (0:ℝ) ≤ 10^60)
  linarith only [price s.W1 e,h,j,s.W1]

theorem test_upper :
    ((depth s:ℝ)+1)*(s.count+1)*10000 ≤ s.W^5 := by
  have u : 10000 ≤ s.W := (by norm_num : (10000:ℝ) ≤ 10^4).trans (width w (by decide))
  refine (mul_le_mul (mul_le_mul (depth_upper w) (count_upper w) (by positivity)
    (sq_nonneg _)) u (by norm_num) (by positivity)).trans_eq ?_
  ring

omit w in
theorem derived_bound (s : Scales) : (4:ℝ)^(depth s) ≤ s.W^(10^70:ℕ) := by
  rw [← log_le_log_iff (by positivity) (pow_pos s.Wp _),log_pow,log_pow,s.logW]
  have t : (depth s:ℝ) ≤ 10^60*s.ℓ+1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) s.ℓp.le)).le
  have l := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4))
    (Nat.cast_nonneg (depth s))
  rw [Nat.cast_pow,Nat.cast_ofNat]
  linarith only [l,t,s.ℓ1]

theorem smoothing_bound : (s.W^(10^90:ℕ))^100 ≤ (s.R:ℝ)^(0.009:ℝ) := by
  rw [← log_le_log_iff (pow_pos (pow_pos s.Wp _) _) (rpow_pos_of_pos s.Rp _),
    log_pow,log_pow,log_rpow s.Rp,s.logW,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
  change _ ≤ 0.009*s.J
  have a : 10^100 ≤ s.q^2 := (w.big (by decide)).trans (le_self_pow₀ s.q1 (by decide))
  have b := (mul_le_mul_of_nonneg_right a s.ℓp.le).trans s.Jlo
  linarith only [b,s.ℓp]

end Tables
end BabaiDiameter.LogLog.Packing
