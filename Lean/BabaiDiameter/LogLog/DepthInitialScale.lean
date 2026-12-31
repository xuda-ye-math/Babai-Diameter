import BabaiDiameter.LogLog.LieInput
import BabaiDiameter.LogLog.Stalled

/-! At a large base volume the local soluble-section parameter can be
chosen as the square of that volume, rounded upwards. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Depth
open Real
open scoped Classical

namespace Initial

variable {s : Scales} {b : ℝ}

theorem ell (huge : 10^600 ≤ s.q) : 10^40 ≤ s.ℓ :=
  (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 40 ≤ 600)).trans
    (huge.trans s.q_le)

theorem base (huge : 10^600 ≤ s.q) (big : s.bStar ≤ b) :
    0 < b ∧ 10^35*s.ℓ ≤ log b := by
  have q : 10^40 ≤ s.q :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 40 ≤ 600)).trans huge
  have p : 0 < s.bStar := mul_pos (log_pos (by norm_num)) (rpow_pos_of_pos s.Wp _)
  have h := log_le_log (by norm_num : (0:ℝ) < 2⁻¹)
    (by linarith only [log_two_gt_d9] : (2:ℝ)⁻¹ ≤ log 2)
  rw [log_inv] at h
  exact ⟨p.trans_le big,by linarith only [h,log_two_lt_d9,log_le_log p big,s.log_bStar,
    mul_le_mul_of_nonneg_right q s.ℓp.le,s.ℓ1]⟩

theorem size (huge : 10^600 ≤ s.q) (big : s.bStar ≤ b) :
    10^30 ≤ b ∧ 1 ≤ log b := by
  obtain ⟨bp,h⟩ := base huge big
  constructor <;> linarith only [s.ℓ1,h,log_le_sub_one_of_pos bp]

def cutoff (b : ℝ) := ⌈b^2⌉₊

theorem large (huge : 10^600 ≤ s.q) (big : s.bStar ≤ b) : 10^30 ≤ cutoff b := by
  have h := (size huge big).1
  have k : 10^30 ≤ (cutoff b:ℝ) :=
    h.trans ((le_self_pow₀ (by linarith only [h] : 1 ≤ b) (by decide : 2 ≠ 0)).trans
      (Nat.le_ceil _))
  exact_mod_cast k

theorem dimension (huge : 10^600 ≤ s.q) (big : s.bStar ≤ b) : s.P ≤ 2^cutoff b := by
  obtain ⟨bp,h⟩ := base huge big
  have logp : log (s.P:ℝ) ≤ b :=
    (log_le_log_iff (s.Wp.trans_le s.W_le_logP) bp).mp
      (s.loglogP_upper.trans (by linarith only [h,s.ℓ1]))
  have lo := (size huge big).1
  have twice : 2*b ≤ (cutoff b:ℝ) := by
    apply le_trans _ (Nat.le_ceil (b^2))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [lo]) bp.le
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow,Nat.cast_ofNat,← log_le_log_iff s.Pp (by positivity),log_pow]
  exact logp.trans (by linarith only [twice,
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (cutoff b))])

theorem rounded (huge : 10^600 ≤ s.q) (big : s.bStar ≤ b) :
    log (cutoff b:ℝ) ≤ 3*log b := by
  obtain ⟨lo,l⟩ := size huge big
  have bp : 0 < b := by linarith
  have pos : 0 < (cutoff b:ℝ) := (sq_pos_of_pos bp).trans_le (Nat.le_ceil _)
  have h : (cutoff b:ℝ) ≤ 2*b^2 := by
    apply (Nat.ceil_lt_add_one (sq_nonneg b)).le.trans
    linarith only [one_le_pow₀ (by linarith only [lo] : 1 ≤ b) (n:=2)]
  have est := log_le_log pos h
  rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat] at est
  linarith only [l,log_two_lt_d9,est]

theorem length (huge : 10^600 ≤ s.q) (big : s.bStar ≤ b) :
    (⌈(10^11:ℝ) * log (cutoff b:ℝ)⌉₊:ℝ) ≤ 10^13 * log b := by
  have one : 1 ≤ (cutoff b:ℝ) := Nat.one_le_cast.mpr ((by decide : 1 ≤ 10^30).trans
    (large huge big))
  apply (Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 10^11)
    (log_nonneg one))).le.trans
  linarith only [(size huge big).2,rounded huge big]

theorem cost (huge : 10^600 ≤ s.q) (big : s.bStar ≤ b) (le : b ≤ s.a.Y)
    {k : ℕ} (bound : (k:ℝ) ≤ 10^13*log b) : (4:ℝ)^k ≤ s.P := by
  have h := log_le_log (base huge big).1 le
  rw [s.logY] at h
  have upper : log b ≤ s.W := h.trans (mul_le_of_le_one_right s.Wp.le
    (by linarith only [log_two_lt_d9]))
  have low : s.W*s.ℓ ≤ log s.P := (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left s.Wp.le (one_le_pow₀ s.q1)) s.ℓp.le).trans s.Plo
  rw [← log_le_log_iff (by positivity) s.Pp,log_pow]
  calc
    _ ≤ (10^13*s.W)*3 := mul_le_mul
      (bound.trans (mul_le_mul_of_nonneg_left upper (by norm_num))) (by
        linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)])
      (log_nonneg (by norm_num)) (mul_nonneg (by norm_num) s.Wp.le)
    _ = s.W*(3*10^13) := by ring
    _ ≤ s.W*s.ℓ := mul_le_mul_of_nonneg_left
      ((by norm_num : (3:ℝ)*10^13 ≤ 10^40).trans (ell huge)) s.Wp.le
    _ ≤ _ := low

end Initial
end BabaiDiameter.LogLog.Depth
