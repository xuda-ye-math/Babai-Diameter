import BabaiDiameter.LogLog.BridgeIntervalStep

/-! The length and total growth of a path follow from its penalty budget. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Scale
variable (N : Scale)

theorem count_exp : (N.m:ℝ) ≤ exp (log N.R*(0.001:ℝ)) := by
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (exp_nonneg _) (by decide : (1000:ℕ)≠0)).mp
  rw [← exp_nat_mul, show (↑(1000:ℕ):ℝ)*(log N.R*0.001) = log N.R by norm_num; ring,
    exp_log N.Rp]
  exact N.short

theorem log_exp : 2*(log N.R+1) ≤ exp (log N.R*(0.009:ℝ)) := by
  have u := mul_le_mul_of_nonneg_right N.log_large N.log_pos.le
  have a := pow_le_pow_left₀
    (show 0 ≤ log N.R * 0.0045 + 1 by linarith only [N.log_pos])
    (add_one_le_exp (log N.R*0.0045)) 2
  rw [sq (exp _),← exp_add,show log N.R*0.0045 + log N.R*0.0045 = log N.R*0.009 by ring] at a
  linarith only [u,N.log_large,a]

theorem allowance_le : N.allowance ≤ exp (log N.R*0.01) := by
  have h := mul_le_mul N.count_exp N.log_exp
    (by linarith only [N.log_pos] : 0 ≤ 2*(log N.R+1)) (exp_nonneg _)
  rw [← exp_add,show log N.R*0.001 + log N.R*0.009 = log N.R*0.01 by ring] at h
  unfold allowance
  linarith only [h]

theorem allowance_factor : 2*N.ξ*N.allowance ≤ log N.R*0.001 := by
  have h : 0 < (N.m:ℝ) := by linarith only [N.mp]
  rw [ξ,allowance]
  field_simp
  linarith only [N.log_large]

theorem length_room {n : ℝ} (h : exp (-log N.R/100)*n ≤ N.allowance) :
    n ≤ N.R^(0.02:ℝ) := by
  rw [← mul_le_mul_iff_right₀ (exp_pos (-log N.R/100)),rpow_def_of_pos N.Rp,← exp_add]
  exact h.trans (N.allowance_le.trans_eq (by congr 1; ring))

end Scale

variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v w : E d} {L : List (Step G d)}

theorem Step.low (a : Step G d) (eqn : a.s.N = N) : exp (-log N.R/100) ≤ a.ε := by
  subst N
  exact a.adm.1.2.2.1

namespace Path
variable (p : Path N U v w L)
include p

theorem cost_lower : exp (-log N.R/100)*(L.length:ℝ) ≤ pathCost L := by
  induction p with
  | nil => rw [List.length_nil,Nat.cast_zero,mul_zero,pathCost_nil]
  | cons a eqn _ _ ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,pathCost_cons]
    linarith only [a.low eqn,ih]

theorem length_le (budget : pathCost L ≤ N.allowance) :
    (L.length:ℝ) ≤ N.R^(0.02:ℝ) :=
  N.length_room (p.cost_lower.trans budget)

end Path

theorem pathFactor_le (budget : pathCost L ≤ N.allowance) :
    pathFactor N L ≤ N.R^(0.001:ℝ) := by
  rw [pathFactor,rpow_def_of_pos N.Rp,exp_le_exp]
  exact (mul_le_mul_of_nonneg_left budget (mul_nonneg (by norm_num) N.ξp.le)).trans
    N.allowance_factor

end BabaiDiameter.LogLog.Bridge
