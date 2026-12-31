import BabaiDiameter.LogLog.BridgeObserveSource

/-! First and second moment inequalities for a shifted observation. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Observation

namespace Source
variable {d : ℕ} (S : Source d)

theorem square_integrable (X : Op d) (v : E d) :
    Integrable (fun z => ‖(X + S.get z) v‖^2) (stdGaussian (E d)) :=
  ((memLp_const (X v)).add (S.get_L2 v)).norm.integrable_sq

theorem square_bounds (X : Op d) (v : E d) :
    let m := ‖(X + S.mean) v‖^2
    let e := ∫ z, ‖(X + S.get z) v‖^2 ∂stdGaussian (E d)
    m ≤ e ∧ e ≤ m + 2 * ⟪v,S.mean v⟫ := by
  have a := norm_variance (S.get_L2 v) (-(X v))
  have b := norm_variance (S.get_L2 v) 0
  simp only [sub_neg_eq_add,sub_zero,← S.eval_applied] at a b
  have n : 0 ≤ ∫ z, ‖S.get z v-S.mean v‖^2 ∂stdGaussian (E d) :=
    integral_nonneg fun _ => sq_nonneg _
  simp only [add_apply,add_comm (X v)]
  constructor
  · linarith only [a,n]
  · linarith only [a,b,S.square v,sq_nonneg ‖S.mean v‖]

theorem hs_integrable (X : Op d) :
    Integrable (fun z => hs2 (X + S.get z)) (stdGaussian (E d)) :=
  integrable_finsetSum _ fun _ _ => S.square_integrable _ _

theorem hs_expectation (X : Op d) :
    (∫ z, hs2 (X + S.get z) ∂stdGaussian (E d)) ≤ hs2 (X+S.mean) + 2 * tr S.mean := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  simp_rw [Strip.hs2_sum _ e, tr, LinearMap.trace_eq_sum_inner _ e]
  rw [Finset.mul_sum,← Finset.sum_add_distrib,
    integral_finsetSum _ (fun i _ => S.square_integrable X (e i))]
  exact Finset.sum_le_sum fun i _ => (S.square_bounds X (e i)).2

end Source

end Observation

end BabaiDiameter.LogLog.Bridge
