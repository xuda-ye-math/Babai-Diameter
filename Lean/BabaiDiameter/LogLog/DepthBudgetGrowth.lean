import BabaiDiameter.LogLog.DepthBudgetRecords

/-! The exponential gain in the number of disjoint tests dominates the
loss from assignments and the length raised to the small power. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth.Budget.Room
open Real
variable {s : Scales} {f β : ℝ} {r i n m : ℕ} (d : Room s f β r i)
include d

private theorem log_tests (mp : 1 ≤ (m:ℝ)) (hi : log (m:ℝ) ≤ 101*r) :
    log ((1+2*((r+i:ℕ):ℝ)*m)*4^(r+i)) ≤ 120*(r:ℝ) := by
  have rp : 0 < (r:ℝ) := zero_lt_one.trans_le d.one
  have pos : 0 < (m:ℝ) := zero_lt_one.trans_le mp
  have le : 1+2*((r+i:ℕ):ℝ)*m ≤ 5*(r:ℝ)*m := by
    linarith only [one_le_mul_of_one_le_of_one_le d.one mp,
      mul_le_mul_of_nonneg_right d.height pos.le]
  have h := log_le_log (by positivity) le
  rw [log_mul (by positivity) pos.ne',log_mul (by norm_num) rp.ne'] at h
  rw [log_mul (by positivity) (by positivity)]
  linarith only [h,d.log_four,hi,d.one,log_le_sub_one_of_pos rp,
    log_le_sub_one_of_pos (show (0:ℝ) < 5 by norm_num)]

private theorem length_cost (huge : 10^600 ≤ s.q) (mp : 1 ≤ (m:ℝ))
    (hi : log (m:ℝ) ≤ 101*r) :
    (1/s.ℓ) * log ((s.R:ℝ)^1200*((1+2*((r+i:ℕ):ℝ)*m)*4^(r+i))) ≤ (r:ℝ)/100 := by
  have ep := s.ℓp
  have large : 10^6 ≤ s.ℓ :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (show 6 ≤ 600 by decide)).trans
      (huge.trans s.q_le)
  have j : log s.R ≤ 2*(s.q^2*s.ℓ) := s.Jhi
  have length := d.log_tests mp hi
  rw [one_div,inv_mul_eq_div,div_le_iff₀ ep,
    log_mul (pow_pos s.Rp _).ne' (by positivity),log_pow,Nat.cast_ofNat]
  have sep : 10^40*s.q^2 ≤ r :=
    (mul_le_mul_of_nonneg_left s.q2 (by norm_num : (0:ℝ) ≤ 10^40)).trans d.wide
  linarith only [j,length,mul_le_mul_of_nonneg_right sep ep.le,
    mul_le_mul_of_nonneg_left large (Nat.cast_nonneg r),Nat.cast_nonneg (α := ℝ) r]

theorem gain (huge : 10^600 ≤ s.q) (mp : 1 ≤ (m:ℝ)) (hi : log (m:ℝ) ≤ 101*r)
    (np : 0 < (n:ℝ)) (lo : log β - (r:ℝ)/6 ≤ log n) :
    f*((s.R:ℝ)^1200*((1+2*((r+i:ℕ):ℝ)*m)*4^(r+i)))^(1/s.ℓ) <
      Real.sqrt ((2:ℝ)^r)*n/20 := by
  have fp := d.fp
  have rp := s.Rp
  rw [← log_lt_log_iff (by positivity) (by positivity),log_mul fp.ne' (by positivity),
    log_rpow (by positivity),log_div (by positivity) (by norm_num),
    log_mul (by positivity) np.ne',log_sqrt (by positivity),log_pow]
  linarith only [d.length_cost huge mp hi,lo,d.mass,d.wide,s.ℓ1,
    log_le_sub_one_of_pos (show (0:ℝ) < 20 by norm_num),
    mul_le_mul_of_nonneg_left Vtlean.NonVN.half_le_log_two (Nat.cast_nonneg r)]

end BabaiDiameter.LogLog.Depth.Budget.Room
