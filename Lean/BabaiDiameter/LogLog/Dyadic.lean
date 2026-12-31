import BabaiDiameter.LogLog.Scale

/-! Dyadic scale for the order of every section. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog
open Real

def bits (X : ℝ) : ℕ := ⌈log (2 * X) / log 2⌉₊

def envelope (w : ℕ) : ℕ := 2 ^ w

def conversion : ℝ := 5 * (log 5 / log (log 3) + 1)

theorem conversion_pos : 0 < conversion := by
  have := loglog_pos (X := 3) le_rfl
  have := log_pos (by norm_num : (1:ℝ) < 5)
  unfold conversion
  positivity

variable {X : ℝ} (hx : 3 ≤ X)
include hx

theorem bits_lower : log X + 1 ≤ (bits X : ℝ) := by
  have x : 0 < X := by linarith
  refine le_trans ?_ (Nat.le_ceil _)
  rw [log_mul (by norm_num) x.ne',le_div_iff₀ (by linarith [log_two_gt_d9] : 0 < log 2)]
  nlinarith [one_lt_log hx,log_two_lt_d9]

theorem bits_upper : (bits X : ℝ) ≤ 5 * log X := by
  have x : 0 < X := by linarith
  have p : 0 ≤ log (2 * X) / log 2 :=
    div_nonneg (log_nonneg (by linarith)) (by linarith [log_two_gt_d9])
  apply (Nat.ceil_lt_add_one p).le.trans
  rw [log_mul (by norm_num) x.ne',← le_sub_iff_add_le,
    div_le_iff₀ (by linarith [log_two_gt_d9] : 0 < log 2)]
  nlinarith [one_lt_log hx,log_two_gt_d9]

theorem bits_pos : 2 < (bits X : ℝ) := by linarith [bits_lower hx,one_lt_log hx]

theorem bits_height : (bits X : ℝ) * log (bits X) ≤ conversion * height X := by
  have bp := bits_pos hx
  have l : log (bits X) ≤ (log 5 / log (log 3) + 1) * log (log X) := by
    refine (log_le_log (by linarith) (bits_upper hx)).trans ?_
    rw [log_mul (by norm_num) (by linarith [one_lt_log hx] : log X ≠ 0),add_mul,one_mul]
    apply add_le_add_left
    have pos := loglog_pos (X := 3) le_rfl
    convert mul_le_mul_of_nonneg_left (loglog_min hx)
      (show 0 ≤ log 5 / log (log 3) from div_nonneg (log_nonneg (by norm_num)) pos.le) using 1
    rw [div_mul_cancel₀ _ pos.ne']
  refine (mul_le_mul (bits_upper hx) l (log_nonneg (by linarith))
    (by linarith [one_lt_log hx])).trans_eq ?_
  unfold conversion height
  ring

theorem envelope_bounds : 2 * X ≤ (envelope (bits X) : ℝ) ∧
    (envelope (bits X) : ℝ) < 4 * X := by
  have x : 0 < X := by linarith
  have l2 : 0 < log 2 := by linarith [log_two_gt_d9]
  have p : 0 ≤ log (2 * X) / log 2 := div_nonneg (log_nonneg (by linarith)) l2.le
  unfold envelope
  push_cast
  constructor
  · rw [← log_le_log_iff (by positivity) (by positivity),log_pow]
    exact (div_le_iff₀ l2).mp (Nat.le_ceil _)
  · rw [← log_lt_log_iff (by positivity) (by positivity),log_pow,
      show 4*X = 2*(2*X) by ring,log_mul (by norm_num) (by positivity)]
    have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one p) l2
    rw [add_mul,div_mul_cancel₀ _ l2.ne'] at this
    unfold bits
    linarith

theorem envelope_slack : X < (envelope (bits X) : ℝ) * log 2 := by
  nlinarith [(envelope_bounds hx).1,log_two_gt_d9]

end BabaiDiameter.LogLog
