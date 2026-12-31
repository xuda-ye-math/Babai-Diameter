import BabaiDiameter.LogLog.BridgeScales

/-! Numerical room in the comparison scales. The auxiliary factor
`A = R^(1/20)` dominates the reciprocal penalties. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Scale
variable (s : Scale)

theorem Ap : 0 < s.A := exp_pos _

theorem A_sqrt : s.A^10 = √s.R := by
  unfold A
  rw [← exp_nat_mul,show (↑(10:ℕ):ℝ)*(log s.R/20) = log s.R/2 by norm_num; ring,
    exp_half,exp_log s.Rp]

theorem A_R : s.A^20 = s.R := by
  rw [show (20:ℕ) = 10*2 by norm_num,pow_mul,s.A_sqrt,sq_sqrt s.Rp.le]

theorem A_low : 100000 ≤ exp (log s.R/40) := by
  have a := add_one_le_exp (log s.R/80)
  have b : 10000 ≤ exp (log s.R/80) := by linarith only [a,s.log_large]
  rw [show log s.R/40 = log s.R/80 + log s.R/80 by ring,exp_add,← sq]
  linarith only [pow_le_pow_left₀ (by norm_num) b 2]

theorem A_big : 1000000 ≤ s.A := by
  unfold A
  rw [show log s.R/20 = log s.R/40 + log s.R/40 by ring,exp_add,← sq]
  linarith only [pow_le_pow_left₀ (by norm_num) s.A_low 2]

theorem A1 : 1 ≤ s.A := by linarith only [s.A_big]

theorem A_le : s.A ≤ s.R := by
  calc
    s.A = s.A^1 := (pow_one _).symm
    _ ≤ s.A^20 := pow_le_pow_right₀ s.A1 (by decide)
    _ = s.R := s.A_R

theorem ξ_inv : s.ξ⁻¹ ≤ s.A := by
  have bound : (s.m:ℝ)^40 ≤ s.R :=
    (pow_le_pow_right₀ s.mp (show 40 ≤ 1000 by norm_num)).trans s.short
  have k : (s.m:ℝ) ≤ exp (log s.R/40) := by
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (exp_nonneg _) (by decide : (40:ℕ)≠0)).mp
    rw [← exp_nat_mul,show (↑(40:ℕ):ℝ)*(log s.R/40) = log s.R by norm_num; ring,exp_log s.Rp]
    exact bound
  rw [ξ,one_div,inv_inv,A,show log s.R/20 = log s.R/40 + log s.R/40 by ring,exp_add]
  exact mul_le_mul s.A_low k (Nat.cast_nonneg _) (exp_nonneg _)

theorem ε_inv {ε : ℝ} (low : exp (-log s.R/100) ≤ ε) : ε⁻¹ ≤ s.A := by
  rw [← one_div]
  refine (one_div_le_one_div_of_le (exp_pos _) low).trans ?_
  rw [one_div,← exp_neg,A,exp_le_exp]
  linarith only [s.log_pos]

theorem R_ρ : s.ρ * s.R ≤ s.T := by
  rw [ρ,s.power_R,T]
  exact s.power_mono (by decide)

theorem tiny : 4 * s.ρ ≤ s.T := by
  linarith only [s.R_ρ,mul_le_mul_of_nonneg_right s.R_large s.ρp.le,s.ρp]

theorem length : 6*s.T ≤ s.L := by
  rw [L,mul_comm (6:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [s.sqrt_large]) s.Tp.le

theorem slack : 100*s.T*s.ρ ≤ s.Λ := by
  rw [mul_assoc,T,ρ,Λ,s.power_mul]
  apply (mul_le_mul_of_nonneg_right (show 100 ≤ s.R by linarith only [s.R_large])
    (s.power_pos _).le).trans_eq
  rw [mul_comm,s.power_R]

end Scale

end BabaiDiameter.LogLog.Bridge
