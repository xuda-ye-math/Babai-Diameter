import BabaiDiameter.LogLog.Segment

/-! Choose a depth with room both for the order of the word and the
double exponential decay. Write J for the logarithm of R. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge.Segment
open Matrix Real Finset
open scoped Classical ComplexOrder MatrixOrder commutatorElement

namespace Rich

variable {s : Scales} {x : Stage s}

theorem log_size (w : World s) : 10^12 ≤ s.J :=
  (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 12 ≤ 600)).trans (w.large.trans (s.q_le.trans s.ℓ_le_J))

theorem height (w : World s) :
    ∃ n : ℕ, (32:ℝ)^n ≤ (s.R:ℝ)^(0.01:ℝ) ∧
      (s.R:ℝ)^220 ≤ (2:ℝ)^(2^n:ℕ) := by
  let n := ⌈s.J/1000⌉₊
  have big := log_size w
  have p := s.Jp
  have lo : s.J/1000 ≤ n := Nat.le_ceil _
  have hi : (n:ℝ) ≤ s.J/1000 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have cn : 400*s.J ≤ (2:ℝ)^n := by
    have poly := pow_div_factorial_le_exp (s.J/2000) (by positivity) 2
    norm_num [Nat.factorial] at poly
    apply le_trans (b:=exp (s.J/2000))
    · linarith only [poly,p,mul_le_mul_of_nonneg_right big p.le]
    rw [← le_log_iff_exp_le (by positivity),log_pow]
    linarith only [lo,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) n)]
  refine ⟨n,?_,?_⟩
  · rw [← log_le_log_iff (by positivity) (rpow_pos_of_pos s.Rp _),log_pow,log_rpow s.Rp,
      show (32:ℝ) = 2^5 by norm_num,log_pow,Nat.cast_ofNat]
    change (n:ℝ)*(5*log 2) ≤ 0.01*s.J
    linarith only [big,hi,
      mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) n)]
  · rw [← log_le_log_iff (pow_pos s.Rp _) (by positivity),log_pow,log_pow,
      Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
    change 220*s.J ≤ (2:ℝ)^n*log 2
    linarith only [cn,p,
      mul_le_mul_of_nonneg_left log_two_gt_d9.le (by positivity : 0 ≤ (2:ℝ)^n)]

theorem length (w : World s) {n : ℕ} (h : (32:ℝ)^n ≤ (s.R:ℝ)^(0.01:ℝ)) :
    2+(8:ℝ)^n*(s.R:ℝ)^(0.05:ℝ) ≤ (s.R:ℝ)^(0.08:ℝ) ∧
    (8:ℝ)^n*(s.R:ℝ)^(0.05:ℝ) ≤ (s.R:ℝ)^(1/8:ℝ) := by
  have cap := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) (by norm_num : (8:ℝ) ≤ 32) n).trans h
  have mid : (8:ℝ)^n*(s.R:ℝ)^(0.05:ℝ) ≤ (s.R:ℝ)^(0.06:ℝ) := by
    rw [show (0.06:ℝ) = 0.01+0.05 by norm_num,rpow_add s.Rp]
    exact mul_le_mul_of_nonneg_right cap (rpow_pos_of_pos s.Rp _).le
  have k : 3 ≤ (s.R:ℝ)^(0.02:ℝ) := by
    rw [← log_le_log_iff (by norm_num) (rpow_pos_of_pos s.Rp _),log_rpow s.Rp]
    change log 3 ≤ 0.02*s.J
    linarith only [log_size w,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  refine ⟨?_,mid.trans (rpow_le_rpow_of_exponent_le s.R1 (by norm_num))⟩
  rw [show (0.08:ℝ) = 0.06+0.02 by norm_num,rpow_add s.Rp]
  have b := one_le_rpow s.R1 (by norm_num : (0:ℝ) ≤ 0.06)
  linarith only [mid,b,mul_le_mul_of_nonneg_left k (zero_le_one.trans b)]

theorem coarse {n : ℕ} (h : (32:ℝ)^n ≤ (s.R:ℝ)^(0.01:ℝ)) : (32:ℝ)^n ≤ s.R :=
  h.trans (by simpa only [rpow_one] using
    rpow_le_rpow_of_exponent_le s.R1 (by norm_num : (0.01:ℝ) ≤ 1))

end Rich
end BabaiDiameter.LogLog.Bridge.Segment
