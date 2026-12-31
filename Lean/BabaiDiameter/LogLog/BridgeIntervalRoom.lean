import BabaiDiameter.LogLog.BridgeIntervalRandom

/-! Comparing the accumulated remainder factors with the interval error budgets. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Scale
variable (N : Scale)

theorem total_room {n f : ℝ} (fp : 1 ≤ f)
    (ns : n ≤ N.R^(0.02:ℝ)) (fs : f ≤ N.R^(0.001:ℝ)) :
    n*f^2 ≤ N.R := by
  rw [sq,← mul_assoc]
  have fp' := zero_le_one.trans fp
  have h := mul_le_mul (mul_le_mul ns fs fp' (rpow_nonneg N.Rp.le _)) fs fp'
    (mul_nonneg (rpow_nonneg N.Rp.le _) (rpow_nonneg N.Rp.le _))
  rw [← rpow_add N.Rp,← rpow_add N.Rp] at h
  exact h.trans (rpow_le_self_of_one_le N.R1 (by norm_num))

theorem interval_exp :
    N.R*exp (-N.J*N.R/100) ≤ exp (-N.J*N.R/200) := by
  conv_lhs =>
    arg 1
    rw [← exp_log N.Rp]
  rw [← exp_add,exp_le_exp]
  linarith only [N.log_scale,N.log_pos,mul_le_mul_of_nonneg_right N.J_half N.Rp.le]

theorem interval_near : N.R^(0.001:ℝ)*N.R^(1.1:ℝ) ≤ N.R^2 := by
  rw [← rpow_add N.Rp,← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le N.R1 (by norm_num)

theorem interval_ratio (i j : ℕ) (h : i+1 ≤ j) (z : ℝ) (zp : 0 ≤ z) :
    N.R*(z/N.power j) ≤ z/N.power i := by
  rw [← mul_div_assoc,div_le_div_iff₀ (N.power_pos _) (N.power_pos _),
    mul_comm N.R z,mul_assoc,mul_comm N.R,N.power_R]
  exact mul_le_mul_of_nonneg_left (N.power_mono h) zp

end Scale

namespace Path
variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v w : E d} {L : List (Step G d)}

variable (p : Path N U v w L)
include p

theorem factor_square (budget : pathCost L ≤ N.allowance) :
    (L.length:ℝ)*(pathFactor N L)^2 ≤ N.R :=
  N.total_room (pathFactor_one _ _) (p.length_le budget) (pathFactor_le budget)

theorem factor_once (budget : pathCost L ≤ N.allowance) :
    (L.length:ℝ)*pathFactor N L ≤ N.R :=
  (mul_le_mul_of_nonneg_left (le_self_pow₀ (pathFactor_one _ _) (by decide : 2 ≠ 0))
    (Nat.cast_nonneg _)).trans (p.factor_square budget)

theorem shift_le (budget : pathCost L ≤ N.allowance) : ‖w-v‖ ≤ N.R^1153 := by
  have h := (le_mul_of_one_le_right (Nat.cast_nonneg _) (pathFactor_one _ _)).trans
    (p.factor_once budget)
  exact p.shift.trans ((N.power_absorb h 1152).trans_eq (N.power_eq _))

omit p in
theorem reach (budget : pathCost L ≤ N.allowance) (g : G)
    (small : ‖U g v-v‖ ≤ N.R^(1.1:ℝ)) :
    pathFactor N L*‖U g v-v‖ ≤ N.R^2 :=
  (mul_le_mul (pathFactor_le budget) small (norm_nonneg _)
    (rpow_nonneg N.Rp.le _)).trans N.interval_near

end Path

end BabaiDiameter.LogLog.Bridge
