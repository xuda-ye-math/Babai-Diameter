import BabaiDiameter.LogLog.BridgeStripColumn

/-! The strip is chosen independently of the orthogonal map. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Strip
open ContinuousLinearMap

variable {d : ℕ} {A C : E d →L[ℝ] E d}

namespace Diag
variable (q : Diag A) (θ : ℝ) {δ : ℝ} (U : E d ≃ₗᵢ[ℝ] E d)

theorem column_bound (j : Fin d) :
    ‖comm (q.P θ) U.toContinuousLinearMap (q.b j)‖^2 ≤ 4 := by
  have h : ‖comm (q.P θ) U.toContinuousLinearMap (q.b j)‖ ≤ 2 := by
    change ‖q.P θ (U (q.b j)) - U (q.P θ (q.b j))‖ ≤ 2
    apply (norm_sub_le _ _).trans
    rw [U.norm_map]
    apply (add_le_add (q.P_contract θ _) (q.P_contract θ _)).trans
    rw [U.norm_map, q.b.orthonormal.1 j]
    norm_num
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by norm_num)

theorem comm_bound (δp : 0 < δ) :
    hs2 (comm (q.P θ) U.toContinuousLinearMap) ≤ 4 * (q.band θ δ).card +
      hs2 (comm A U.toContinuousLinearMap) / δ^2 := by
  classical
  let V := U.toContinuousLinearMap
  have col (j : Fin d) : ‖comm (q.P θ) V (q.b j)‖^2 ≤
      (if j ∈ q.band θ δ then (4:ℝ) else 0) + ‖comm A V (q.b j)‖^2 / δ^2 := by
    by_cases h : j ∈ q.band θ δ
    · rw [ite_eq_left h]
      exact (q.column_bound θ U j).trans (le_add_of_nonneg_right (by positivity))
    rw [ite_eq_right h,zero_add]
    exact q.column_out V δp j h
  rw [hs2_sum _ q.b,hs2_sum _ q.b]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => col j)).trans_eq
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter, mul_comm _ (4:ℝ)]

theorem gram_comm (r : Diag (gram C)) (δp : 0 < δ) :
    hs2 (comm (r.P θ) U.toContinuousLinearMap) ≤ 4 * (r.band θ δ).card +
      4 * ‖C‖^2 * hs2 (comm C U.toContinuousLinearMap) / δ^2 :=
  (r.comm_bound θ U δp).trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (comm_gram C U) (sq_nonneg _)))

end Diag

end Strip

end BabaiDiameter.LogLog.Bridge
