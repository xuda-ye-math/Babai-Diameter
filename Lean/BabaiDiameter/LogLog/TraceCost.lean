import BabaiDiameter.LogLog.TraceDistill

/-! A fixed polynomial enlargement pays for all the contractions. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Trace
open Matrix Real Finset Balance Motion
open scoped ComplexOrder
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]

def factor : ℝ := 100*(tests:ℝ)^2

theorem factor_eq : factor = 10^210 := by norm_num [factor,count]
theorem factor_low : 1 ≤ factor := by rw [factor_eq]; norm_num

variable {X : ℕ} (large : (10:ℝ)^40 ≤ X)
include large
theorem rounds :
    ∃ m : ℕ, factor^m ≤ (X:ℝ)^20000 ∧ 40000*(X:ℝ)^2 < (2:ℝ)^m := by
  have x : 1 ≤ (X:ℝ) := by linarith
  have p := zero_lt_one.trans_le x
  have hi : 1 ≤ log (X:ℝ) := by
    have a := log_le_log (by norm_num : (0:ℝ) < 2^2) (by linarith : (2:ℝ)^2 ≤ X)
    rw [log_pow] at a
    push_cast at a
    linarith only [a,log_two_gt_d9]
  let m := ⌈8*log (X:ℝ)⌉₊
  have nn : 0 ≤ 8*log (X:ℝ) := by linarith
  have a : 8*log (X:ℝ) ≤ m := Nat.le_ceil _
  have b : (m:ℝ) < 9*log (X:ℝ) := (Nat.ceil_lt_add_one nn).trans_le (by linarith)
  refine ⟨m,?_,?_⟩
  · have lo := zero_lt_one.trans_le factor_low
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_pow,factor_eq,log_pow]
    push_cast
    have l := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10))
      (Nat.cast_nonneg (α:=ℝ) m)
    linarith only [l,b,hi]
  · refine lt_trans (b:=(X:ℝ)^3) ?_ ?_
    · rw [pow_succ' _ 2]
      exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
    · apply (log_lt_log_iff (by positivity) (by positivity)).mp
      rw [log_pow,log_pow]
      push_cast
      linarith only [a,hi,mul_le_mul_of_nonneg_left log_two_gt_d9.le
        (Nat.cast_nonneg (α:=ℝ) m)]

theorem fit_error {ε : ℝ} {d : ℕ} (prec : ε ≤ 1/(X:ℝ)^1000)
    (dim : (d:ℝ) ≤ (X:ℝ)^3) :
    ε ≤ 1/10^51 ∧ factor*ε*√(d:ℝ) ≤ 1/10^9 := by
  have l : 1 ≤ (X:ℝ) := by linarith
  have p := zero_lt_one.trans_le l
  have big : (10:ℝ)^240 ≤ (X:ℝ)^998 :=
    (show (10:ℝ)^240 ≤ (10^40)^6 by norm_num).trans
      ((pow_le_pow_left₀ (by positivity) large _).trans (pow_le_pow_right₀ l (by decide)))
  have pos := zero_lt_one.trans_le factor_low
  constructor
  · exact prec.trans (one_div_le_one_div_of_le (by positivity)
      ((le_trans (by norm_num) big).trans (pow_le_pow_right₀ l (by decide))))
  · apply (mul_le_mul (mul_le_mul_of_nonneg_left prec pos.le) (floor_root large dim)
      (sqrt_nonneg _) (by positivity)).trans
    rw [factor_eq,show 1000 = 998+2 from rfl,pow_add]
    field_simp
    linarith only [big]

end BabaiDiameter.LogLog.Trace
