import BabaiDiameter.LogLog.RootWord
import BabaiDiameter.LogLog.QuantumExtract
import BabaiDiameter.LogLog.DifferenceCut

/-! Rounding the number of tests and controlling the sampling error
at the two scales used for the root word and the outer average. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Real

def testCount (s : Scales) := ⌊s.W^(1/20:ℝ)⌋₊

theorem count_specs {s : Scales} (large : 10^600 ≤ s.q) :
    100 ≤ testCount s ∧ ((testCount s:ℝ)^20 ≤ s.W) ∧
    (s.ℓ/40 ≤ log (testCount s)) ∧
    (100*(10:ℝ)^243 ≤ Real.sqrt (Real.sqrt (testCount s))) := by
  have raw : s.ℓ^2 ≤ s.W^(1/20:ℝ) := by
    rw [one_div,le_rpow_inv_iff_of_pos (sq_nonneg _) s.Wp.le (by norm_num)]
    rw [← show ((20:ℕ):ℝ) = 20 by norm_num,rpow_natCast,← pow_mul]
    exact s.ℓpow (by decide)
  have lo : 100 ≤ testCount s := by
    apply Nat.le_floor
    apply le_trans _ raw
    apply le_trans _ (pow_le_pow_left₀ (by norm_num) s.ℓ_large 2)
    norm_num
  have round : s.W^(1/20:ℝ) ≤ 2*(testCount s:ℝ) := by
    have b : s.W^(1/20:ℝ) < (testCount s:ℝ)+1 := Nat.lt_floor_add_one _
    have lower : 100 ≤ (testCount s:ℝ) := by exact_mod_cast lo
    linarith only [b,lower]
  refine ⟨lo,?_,?_,?_⟩
  · have b : (testCount s:ℝ) ≤ s.W^(1/20:ℝ) :=
      Nat.floor_le (Real.rpow_nonneg s.Wp.le _)
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) b 20).trans_eq
    rw [one_div,← show ((20:ℕ):ℝ) = 20 by norm_num]
    exact rpow_inv_natCast_pow s.Wp.le (by decide)
  · have lower : 100 ≤ (testCount s:ℝ) := by exact_mod_cast lo
    have kp : 0 < (testCount s:ℝ) := by linarith
    have loground := log_le_log (rpow_pos_of_pos s.Wp _) round
    rw [log_rpow s.Wp,s.logW,log_mul (by norm_num) kp.ne'] at loground
    linarith only [loground,log_two_lt_d9,s.ℓ_large]
  apply Real.le_sqrt_of_sq_le
  apply Real.le_sqrt_of_sq_le
  rw [show (100:ℝ) = 10^2 by norm_num,← pow_add,← pow_mul,← pow_mul]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  apply le_trans _ (raw.trans round)
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (large.trans s.q_le) 2)
  let m := (2+243)*2*2
  have d : 2*(10:ℝ)^m ≤ 10^(m+1) := by
    rw [pow_succ' (10:ℝ) m]
    exact mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 10)
      (pow_nonneg (by norm_num : (0:ℝ) ≤ 10) m)
  rw [← pow_mul]
  exact d.trans (pow_le_pow_right₀ (by norm_num) (by decide))

theorem sampling_error {s : Scales} {d : ℝ} (dp : 0 < d) (dim : d ≤ (s.a.Y:ℝ)^2)
    {k : ℕ} (lo : 100 ≤ k) (hi : (k:ℝ)^20 ≤ s.W) :
    2*(2/Real.sqrt ((↑(k^4:ℕ)):ℝ) + ((↑(s.a.W^10:ℕ)):ℝ)/s.P +
      10*Real.sqrt (log d/((↑(s.a.W^10:ℕ)):ℝ))) ≤ 1/(k:ℝ) := by
  have lower : 100 ≤ (k:ℝ) := by exact_mod_cast lo
  have kp : 0 < (k:ℝ) := by linarith only [lower]
  have le : (k:ℝ) ≤ s.W :=
    (le_self_pow₀ (by linarith only [lower] : 1 ≤ (k:ℝ)) (by decide : 20 ≠ 0)).trans hi
  have wy : s.W ≤ (s.a.Y:ℝ) := Nat.cast_le.mpr Nat.lt_two_pow_self.le
  have budget : s.W^12 ≤ (s.P:ℝ) := (pow_le_pow_left₀ s.Wp.le wy 12).trans
    (s.Y_power (by norm_num; linarith only [s.ℓ_large]))
  have logd : log d ≤ 2*s.W := by
    have h := log_le_log dp dim
    rw [log_pow,s.logY,Nat.cast_ofNat] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right s.Wp.le (by linarith only [log_two_lt_d9])) (by norm_num))
  have second : s.W^10/(s.P:ℝ) ≤ 1/(k:ℝ)^2 := by
    rw [div_le_div_iff₀ s.Pp (by positivity),one_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ kp.le le 2)
      (pow_nonneg s.Wp.le _))
    rw [← pow_add]
    exact budget
  have third : Real.sqrt (log d/s.W^10) ≤ 1/(k:ℝ)^2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [div_pow,one_pow,← pow_mul,div_le_div_iff₀ (pow_pos s.Wp _) (by positivity),one_mul]
    calc
      _ ≤ 2*s.W*s.W^4 := mul_le_mul logd (pow_le_pow_left₀ kp.le le _)
        (by positivity) (by have := s.Wp; positivity)
      _ ≤ s.W*s.W*s.W^4 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [s.W_large]) s.Wp.le) (pow_nonneg s.Wp.le _)
      _ = s.W^6 := by ring
      _ ≤ _ := pow_le_pow_right₀ s.W1 (by decide)
  rw [Nat.cast_pow,Nat.cast_pow,show (k:ℝ)^4 = ((k:ℝ)^2)^2 by ring,
    Real.sqrt_sq (sq_nonneg _)]
  change 2*(2/(k:ℝ)^2 + s.W^10/(s.P:ℝ) + 10*Real.sqrt (log d/s.W^10)) ≤ _
  apply le_trans (b:=(26:ℝ)/(k:ℝ)^2)
  · apply le_trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl second)
        (mul_le_mul_of_nonneg_left third (by norm_num : (0:ℝ) ≤ 10))) (by norm_num))
    exact le_of_eq (by ring)
  field_simp
  linarith only [lower]

end BabaiDiameter.LogLog.Quantum
