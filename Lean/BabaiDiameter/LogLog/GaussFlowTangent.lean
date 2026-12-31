import BabaiDiameter.LogLog.GaussFlowPath

/-! A lower tangent for log-sum-exp and a quadratic remainder for each component. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss

open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

variable {Λ : Type} [Fintype Λ] (μ : Law Λ) (A : Λ → Matrix I I ℂ)

namespace Flow

theorem post_exp (x y : E I) :
    (posterior μ A x).ex (fun i =>
      exp (log (like μ A x)-log (like μ A y)-(ll (A i) x-ll (A i) y))) = 1 := by
  rw [Law.ex_eq_sum_mass]
  calc
    _ = ∑ i, (posterior μ A y).mass i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [post_mass,post_mass,exp_sub,exp_sub,exp_sub,
        exp_log (like_pos _ _ _),exp_log (like_pos _ _ _)]
      have hx := like_pos μ A x
      have hy := like_pos μ A y
      field_simp
    _ = 1 := Law.sum_mass _

theorem tangent (x y : E I) :
    log (like μ A x)-log (like μ A y) ≤
      (posterior μ A x).ex (fun i => ll (A i) x-ll (A i) y) := by
  have h := (posterior μ A x).ex_mono (fun i =>
    add_one_le_exp (log (like μ A x)-log (like μ A y)-(ll (A i) x-ll (A i) y)))
  rw [post_exp,Law.ex_add,Law.ex_sub,Law.ex_const,Law.ex_const] at h
  linarith only [h]

theorem ll_diff {T : Matrix I I ℂ} (pd : T.PosDef) (x y : E I) :
    ll T x-ll T y = ⟪applyM (1-T⁻¹) x,x-y⟫_ℝ -
      ⟪x-y,applyM (1-T⁻¹) (x-y)⟫_ℝ / 2 := by
  have sa : (1-T⁻¹).IsHermitian := isHermitian_one.sub pd.inv.isHermitian
  have eq (u v : E I) : ⟪applyM (1-T⁻¹) u,v⟫_ℝ = ⟪u,applyM (1-T⁻¹) v⟫_ℝ := by
    rw [adjoint,sa.eq]
  have e : ⟪y,applyM (1-T⁻¹) x⟫_ℝ = ⟪x,applyM (1-T⁻¹) y⟫_ℝ := by
    rw [real_inner_comm,eq]
  rw [ll,ll,show applyM (1-T⁻¹) (x-y) =
      applyM (1-T⁻¹) x - applyM (1-T⁻¹) y from map_sub (Rotation.op _) x y,
    inner_sub_left,inner_sub_right,inner_sub_right,inner_sub_right,e,eq x x,eq x y]
  ring

theorem ll_bound {T : Matrix I I ℂ} (pd : T.PosDef) {d : ℝ} (cap : (1-T⁻¹).opNorm ≤ d)
    (x y : E I) :
    ll T x-ll T y ≤ ⟪applyM (1-T⁻¹) x,x-y⟫_ℝ + d*‖x-y‖^2 := by
  have n := (op_bound (1-T⁻¹) (x-y)).trans (mul_le_mul_of_nonneg_right cap (norm_nonneg _))
  have h := (abs_real_inner_le_norm (x-y) (applyM (1-T⁻¹) (x-y))).trans
    (mul_le_mul_of_nonneg_left n (norm_nonneg _))
  rw [ll_diff pd]
  linarith only [(abs_le.mp h).1,(abs_nonneg _).trans h]

end Flow

end BabaiDiameter.LogLog.Gauss
