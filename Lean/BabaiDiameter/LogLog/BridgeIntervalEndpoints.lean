import BabaiDiameter.LogLog.BridgeIntervalRoom

/-! Endpoint estimates for the commutator, the orbit and both Taylor tests. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Path
variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v w : E d} {L : List (Step G d)}

variable (p : Path N U v w L) (budget : pathCost L ≤ N.allowance)
include p budget

theorem derivative_le : ‖forward (L.map Step.data)‖ ≤ N.R^(0.001:ℝ) :=
  p.derivative.trans (pathFactor_le budget)

theorem lipschitz_le (x y : E d) :
    ‖applyPath L x-applyPath L y‖ ≤ N.R^(0.001:ℝ)*‖x-y‖ :=
  (p.lipschitz x y).trans (mul_le_mul_of_nonneg_right (pathFactor_le budget) (norm_nonneg _))

theorem displacement_le (g : G) :
    ‖U g w-w‖ ≤ N.R^(0.001:ℝ)*‖U g v-v‖ :=
  (p.displacement g).trans (mul_le_mul_of_nonneg_right (pathFactor_le budget) (norm_nonneg _))

theorem track_le (g : G) (small : ‖U g v-v‖ ≤ N.R^(1.1:ℝ)) :
    ‖(U g w-w)-applyPath L (U g v-v)‖ ≤ exp (-N.J*N.R/200)*‖U g v-v‖ := by
  apply (p.track g (reach budget g small)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (p.factor_once budget) (exp_nonneg _)).trans N.interval_exp) (norm_nonneg _)

theorem intertwine_le (g : G) (small : ‖U g v-v‖ ≤ N.R^(1.1:ℝ)) :
    let C := forward (L.map Step.data)
    √(hs2 (C.comp (U g).toContinuousLinearMap - (U g).toContinuousLinearMap.comp C)) ≤
    √N.J/N.R^1140 := by
  apply (p.intertwine g (reach budget g small)).trans
  rw [← N.power_eq]
  exact (mul_le_mul_of_nonneg_right (p.factor_once budget)
    (div_nonneg (sqrt_nonneg _) (N.power_pos _).le)).trans
    (N.interval_ratio _ _ (by decide) _ (sqrt_nonneg _))

theorem taylor_le (h : E d) (small : ‖h‖ ≤ N.R^2) :
    ‖applyPath L h-forward (L.map Step.data) h‖ ≤ ‖h‖^2*(√N.J/N.R^1148) := by
  have a : pathFactor N L*‖h‖ ≤ N.R^4 := by
    apply (mul_le_mul ((pathFactor_le budget).trans (Strip.lip_one N)) small
      (norm_nonneg _) N.Rp.le).trans
    rw [mul_comm,← pow_succ]
    exact pow_le_pow_right₀ N.R1 (by decide)
  apply (p.taylor h a).trans
  rw [mul_left_comm,← N.power_eq 1148]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (p.factor_square budget)
    (div_nonneg (sqrt_nonneg _) (N.power_pos _).le)).trans
    (N.interval_ratio _ _ (by decide) _ (sqrt_nonneg _))) (sq_nonneg _)

theorem random_le {r : ℝ} (rp : 0 < r) (hi : r ≤ N.R^(0.4:ℝ))
    (a : E d) (near : ‖a‖ ≤ 100*r)
    {ι : Type} [Fintype ι] (μ : Law ι) (b : ι → E d)
    (proxy : Proxy μ b (N.R^45/N.J)) (bounded : ∀ i, ‖b i‖ ≤ 100) :
    μ.ex (fun i => ‖applyPath L (a+r • b i)-applyPath L a-
      r • forward (L.map Step.data) (b i)‖^2) ≤ (r/N.R^95)^2 := by
  have m := mul_le_mul (pathFactor_le budget) near (norm_nonneg _) (rpow_nonneg N.Rp.le _)
  rw [← mul_assoc,mul_comm _ (100:ℝ)] at m
  have c : pathFactor N L * ‖ContinuousLinearMap.id ℝ (E d)‖ ≤ N.R^(0.001:ℝ) :=
    (mul_le_of_le_one_right (pathFactor_pos _ _).le
      ContinuousLinearMap.norm_id_le).trans (pathFactor_le budget)
  have h := p.random rp hi a m _ c μ b proxy bounded
  have e := h.trans ((mul_le_mul_of_nonneg_right (p.factor_once budget)
    (div_pos rp (N.power_pos _)).le).trans (N.interval_ratio 95 200 (by decide) r rp.le))
  rw [N.power_eq] at e
  exact (sqrt_le_iff.mp e).2

end Path

end BabaiDiameter.LogLog.Bridge
