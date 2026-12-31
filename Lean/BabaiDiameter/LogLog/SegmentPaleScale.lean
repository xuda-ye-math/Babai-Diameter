import BabaiDiameter.LogLog.SegmentPaleTest

/-! The depth of the iteration fits in the separation window and reduces
its initial cost by at least the required power of the path scale. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge.Segment
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder commutatorElement Classical

namespace Pale

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}

theorem count_size (w : World s) : 100*(s.count:ℝ) ≤ s.W^2 := by
  have b : (10:ℝ)^503 ≤ s.W := (w.big (by decide)).trans (s.q_le.trans s.ℓ_le)
  apply (mul_le_mul_of_nonneg_left s.count_le (by norm_num : (0:ℝ) ≤ 100)).trans
  rw [← mul_assoc,sq,show 100*(10:ℝ)^501 = 10^503 by
    rw [pow_succ' (10:ℝ) 502,pow_succ' (10:ℝ) 501,← mul_assoc]
    norm_num]
  exact mul_le_mul_of_nonneg_right b s.Wp.le

theorem count_radius (w : World s) : (s.count:ℝ) ≤ (s.R:ℝ)^(0.1:ℝ) :=
  w.count_small.trans ((pow_le_pow_right₀ s.W1 (by decide : 2 ≤ 5)).trans
    ((Active.word_room s).trans (rpow_le_rpow_of_exponent_le s.R1 (by norm_num))))

theorem depth (s : Scales) :
    ∃ n : ℕ, (8:ℝ)^n ≤ (s.R:ℝ)^(0.01:ℝ) ∧ (s.R:ℝ)^200 ≤ s.W^(2*n:ℕ) := by
  let n := ⌈s.J/1000⌉₊
  have q : (10:ℝ)^10 ≤ s.ℓ := s.large.trans s.q_le
  have h := Nat.ceil_lt_add_one (div_nonneg s.Jp.le (by norm_num : (0:ℝ) ≤ 1000))
  have l : s.J/1000 ≤ (n:ℝ) := Nat.le_ceil _
  refine ⟨n,?_,?_⟩
  · rw [← log_le_log_iff (by positivity) (rpow_pos_of_pos s.Rp _),log_pow,log_rpow s.Rp]
    change (n:ℝ)*log 8 ≤ 0.01*s.J
    have le := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8))
      (Nat.cast_nonneg n)
    change (n:ℝ) < _ at h
    linarith only [h,le,q,s.ℓ_le_J]
  rw [← log_le_log_iff (pow_pos s.Rp _) (pow_pos s.Wp _),log_pow,log_pow,s.logW,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  change 200*s.J ≤ 2*(n:ℝ)*s.ℓ
  linarith only [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg n),l,s.Jp]

theorem reach {n : ℕ} (h : (8:ℝ)^n ≤ (s.R:ℝ)^(0.01:ℝ)) :
    (8:ℝ)^n*(s.R:ℝ)^(0.1:ℝ) ≤ (s.R:ℝ)^(1/8:ℝ) := by
  apply (mul_le_mul_of_nonneg_right h (rpow_nonneg s.Rp.le _)).trans
  rw [← rpow_add s.Rp]
  exact rpow_le_rpow_of_exponent_le s.R1 (by norm_num)

theorem rank (a : Segment x) : (Fintype.card a.I:ℝ) ≤ (s.R:ℝ)*x.base := by
  have e : exp 600 ≤ (s.R:ℝ) := (exp_le_exp.mpr (by norm_num)).trans (Active.rad_large s)
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) s.J1).trans
    (a.rank.trans (mul_le_mul_of_nonneg_right e a.bp.le))

theorem mass (s : Scales) : 1000 ≤ (s.R:ℝ) :=
  (show 1000 ≤ exp (10^6) by linarith only [add_one_le_exp ((10:ℝ)^6)]).trans (Active.rad_large s)

end Pale
end BabaiDiameter.LogLog.Bridge.Segment
