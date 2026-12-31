import BabaiDiameter.LogLog.SegmentFineProjection

/-! Rank, width, and radius budgets for a commuting subset of the segment. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge.Segment
open Matrix Real
open scoped ComplexOrder MatrixOrder

namespace Fine
variable {s : Scales} {x : Stage s}

theorem width (s : Scales) : s.W ≤ (s.R:ℝ) := by
  rw [←log_le_log_iff s.Wp s.Rp,s.logW]
  exact s.ℓ_le_J

theorem high (w : World s) : exp 600 ≤ s.J := by
  apply le_trans _ (w.large.trans (s.q_le.trans s.ℓ_le_J))
  have h := pow_le_pow_left₀ (exp_pos 1).le
    (exp_one_lt_three.le.trans (by norm_num : (3:ℝ) ≤ 10)) 600
  rw [←exp_nat_mul,mul_one,Nat.cast_ofNat] at h
  exact h

theorem dimension (a : Segment x) (w : World s) : (Fintype.card a.I : ℝ) ≤ x.base := by
  apply le_of_mul_le_mul_right _ s.Jp
  exact a.rank.trans ((mul_le_mul_of_nonneg_right (high w) a.bp.le).trans_eq (mul_comm _ _))

theorem entropy (a : Segment x) (w : World s) : s.W^100 ≤ x.base := by
  obtain ⟨bp,lo⟩ := Depth.Initial.base w.large a.big
  rw [←log_le_log_iff (pow_pos s.Wp _) bp,log_pow,s.logW,Nat.cast_ofNat]
  linarith only [lo,s.ℓp]

theorem fit (s : Scales) : (s.R:ℝ)^(0.004:ℝ) ≤ s.R := by
  simpa only [rpow_one] using rpow_le_rpow_of_exponent_le s.R1 (by norm_num : (0.004:ℝ) ≤ 1)

theorem pair (s : Scales) :
    (s.R:ℝ)^(0.004:ℝ)+(s.R:ℝ)^(0.004:ℝ) ≤ (s.R:ℝ)^(0.05:ℝ) := by
  have t : 2 ≤ (s.R:ℝ)^(0.046:ℝ) := by
    rw [←log_le_log_iff (by norm_num) (rpow_pos_of_pos s.Rp _),log_rpow s.Rp]
    change log 2 ≤ 0.046*s.J
    linarith only [log_two_lt_d9,s.large.trans (s.q_le.trans s.ℓ_le_J)]
  rw [←two_mul,show (0.05:ℝ) = 0.046 + 0.004 by norm_num,rpow_add s.Rp]
  exact mul_le_mul_of_nonneg_right t (rpow_pos_of_pos s.Rp _).le

end Fine

end BabaiDiameter.LogLog.Bridge.Segment
