import BabaiDiameter.LogLog.DepthBudgetTests

/-! Reserve an exponentially small fraction of the mass for assignments
to each ball. Taking the ceiling loses at most one nat of entropy. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth.Budget.Room
open Real
variable {s : Scales} {f β : ℝ} {r i n c : ℕ} (d : Room s f β r i)

private theorem log_card (cp : 0 < (c:ℝ)) (hc : c^8 ≤ 2^r) :
    log (c:ℝ) ≤ (r:ℝ)/8 := by
  have le : (c:ℝ)^8 ≤ (2:ℝ)^r := by exact_mod_cast hc
  have e := log_le_log (pow_pos cp _) le
  rw [log_pow,log_pow,Nat.cast_ofNat] at e
  linarith only [e,mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg r),
    Nat.cast_nonneg (α := ℝ) r]

include d

private theorem log_length (np : 0 < (n:ℝ)) (lo : log β - (r:ℝ)/6 ≤ log n) :
    log (1+((4^(r+i)+n:ℕ):ℝ)) ≤ 2 + log n := by
  have le : (4:ℝ)^(r+i) ≤ n := by
    rw [← log_le_log_iff (by positivity) np]
    linarith only [lo,d.log_four,d.small,d.mass,d.wide,s.ℓp]
  have one : 1 ≤ (n:ℝ) := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)).trans le
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ log (3*(n:ℝ)) := log_le_log (by positivity) (by linarith only [le,one])
    _ ≤ _ := by
      rw [log_mul (by norm_num) np.ne']
      linarith only [log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]

theorem records :
    ∃ n : ℕ, 0 < (n:ℝ) ∧ log β - (r:ℝ)/6 ≤ log n ∧
      ∀ c : ℕ, c^8 ≤ 2^r →
        (c:ℝ)*(8*(1+((4^(r+i)+n:ℕ):ℝ))*(log s.P)^11/β) ≤ 1/20 := by
  let n := rounded (log β - (r:ℝ)/6)
  have np : 0 < (n:ℝ) := rounded_pos _
  have lo : log β - (r:ℝ)/6 ≤ log n := rounded_lo _
  have hi : log (n:ℝ) ≤ log β - (r:ℝ)/6 + 1 :=
    rounded_hi (by linarith only [d.small,d.mass,d.wide,s.ℓp])
  refine ⟨n,np,lo,?_⟩
  intro c hc
  by_cases z : c = 0
  · rw [z,Nat.cast_zero,zero_mul]
    norm_num
  have cp : 0 < (c:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)
  have pos := s.Wp.trans_le s.W_le_logP
  have bp := d.bp
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul cp.ne' (by positivity),
    log_div (by positivity) bp.ne',log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat,
    log_div (by norm_num) (by norm_num),log_one]
  linarith only [log_card cp hc,d.log_length np lo,hi,s.loglogP_upper,d.wide,s.ℓ1,
    log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num),
    log_le_sub_one_of_pos (show (0:ℝ) < 20 by norm_num)]

end BabaiDiameter.LogLog.Depth.Budget.Room
