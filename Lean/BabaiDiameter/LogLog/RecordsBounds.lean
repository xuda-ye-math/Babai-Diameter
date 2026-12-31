import BabaiDiameter.LogLog.RecordsData

/-! Uniform bounds for the test words and the two record counts. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Records
open Real Vtlean.NonVN
open scoped Classical

variable {G Y : Type} [Group G] {s : Scales} {f : Frame s}
  {m : ℕ} {σ : ℝ}

theorem word_limit (s : Scales) : 12*s.short ≤ (s.P:ℝ)^60 := by
  apply le_trans _ (pow_le_pow_right₀ s.P1 (by decide : 6 ≤ 60))
  rw [Scales.short,pow_succ' (s.P:ℝ) 5,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [s.P_large]) (by positivity)

theorem quotient_limit (s : Scales) : s.ℓ^10*s.W^2 ≤ s.W^3 := by
  rw [pow_succ' s.W 2]
  exact mul_le_mul_of_nonneg_right (s.ℓpow (by decide)) (sq_nonneg _)

theorem quotient_lt (s : Scales) : s.ℓ^10*s.W^2 < s.W^6 :=
  (quotient_limit s).trans_lt (pow_lt_pow_right₀ (by linarith only [s.W_large]) (by decide))

variable {A T : Finset f.Q} (d : Data s f m A T σ)
include d

theorem Data.huge : 10^600 ≤ s.W := d.large.trans (s.q_le.trans s.ℓ_le)

theorem Data.length : (m:ℝ) ≤ s.W^2 := by
  rw [sq]
  exact d.ml.trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 501 ≤ 600)).trans d.huge) s.Wp.le)

theorem Data.window : 4*(m:ℝ)+12 ≤ s.W^3 := by
  have w : 16 ≤ s.W := by linarith only [s.W_large]
  rw [pow_succ' s.W 2]
  apply le_trans _ (mul_le_mul_of_nonneg_right w (sq_nonneg _))
  linarith only [d.length,one_le_pow₀ (n:=2) s.W1]

omit d in
theorem expense {a : ℝ} (ha : 1 ≤ a) (fit : a*10 ≤ s.W)
    (length : (m:ℝ) ≤ s.W^2) :
    (m:ℝ) * (s.ℓ^10*s.W^2 + a*s.W^3) < s.W^6 := by
  have c : 1+a < s.W := by linarith only [ha,fit]
  have bound : s.ℓ^10*s.W^2 + a*s.W^3 < s.W^4 := by
    apply lt_of_le_of_lt (add_le_add (quotient_limit s) le_rfl)
    have h := mul_lt_mul_of_pos_right c (pow_pos s.Wp 3)
    rw [add_mul,one_mul,← pow_succ'] at h
    exact h
  exact (mul_le_mul_of_nonneg_right length (add_nonneg
    (mul_nonneg (pow_nonneg s.ℓp.le _) (sq_nonneg _))
    (mul_nonneg (zero_le_one.trans ha) (pow_nonneg s.Wp.le _)))).trans_lt
      ((mul_lt_mul_of_pos_left bound (pow_pos s.Wp 2)).trans_eq (pow_add s.W 2 4).symm)

omit d in
theorem power_expense {a b : ℕ} (h : a+1 ≤ b) (huge : 10^b ≤ s.W) (length : (m:ℝ) ≤ s.W^2) :
    (m:ℝ) * (s.ℓ^10*s.W^2 + 10^a*s.W^3) < s.W^6 := by
  have le := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) h).trans huge
  rw [pow_succ] at le
  exact expense (a:=(10:ℝ)^a) (one_le_pow₀ (by norm_num)) le length

set_option maxRecDepth 15000 in
theorem Data.fit : (m:ℝ) * (s.ℓ^10*s.W^2 + 10^530*s.W^3) < s.W^6 := by
  exact power_expense (s:=s) (m:=m) (a:=530) (b:=600) (by decide) d.huge d.length

end BabaiDiameter.LogLog.Records
