import BabaiDiameter.LogLog.BridgeIntervalPath

/-! A common one-step factor for anchors, tangent maps and first derivatives. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Scale.Window
variable {N : Scale} {σ ε t : ℝ} (w : N.Window σ ε t)
include w

theorem slack_multiplier : exp (-9*log N.R/10) ≤ ε*N.ξ := by
  rw [← inv_le_inv₀ (mul_pos w.ep N.ξp) (exp_pos _),mul_inv,← exp_neg]
  apply (mul_le_mul w.inv N.ξ_inv (inv_nonneg.mpr N.ξp.le) N.Ap.le).trans
  rw [Scale.A,← exp_add,exp_le_exp]
  linarith only [N.log_pos]

theorem bound_multiplier :
    1+ε*N.ξ+exp (-9*log N.R/10) ≤ N.multiplier ε :=
  (show 1+ε*N.ξ+exp (-9*log N.R/10) ≤ 2*N.ξ*ε+1 by
    linarith only [w.slack_multiplier]).trans (add_one_le_exp _)

theorem linear_multiplier : 1+ε*N.ξ ≤ N.multiplier ε :=
  (le_add_of_nonneg_right (exp_nonneg _)).trans w.bound_multiplier

end Scale.Window

namespace Step
variable {G : Type} [Group G] [Fintype G] {d : ℕ} (a : Step G d)
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)}

theorem derivative_norm (eqn : a.s.N = N) : ‖a.data.2‖ ≤ N.multiplier a.ε := by
  subst N
  exact (a.s.B_norm a.adm 1 a.s.w).trans a.adm.1.linear_multiplier

theorem lipschitz (eqn : a.s.N = N) (x y : E d) :
    ‖a.map x - a.map y‖ ≤ N.multiplier a.ε * ‖x-y‖ := by
  subst N
  rw [map,map,sub_sub_sub_cancel_right]
  have b := a.s.B_lipschitz a.adm 1 (a.s.w+x) (a.s.w+y)
  rw [add_sub_add_left_eq_sub] at b
  exact b.trans (mul_le_mul_of_nonneg_right a.adm.1.linear_multiplier (norm_nonneg _))

theorem map_norm (eqn : a.s.N = N) (x : E d) : ‖a.map x‖ ≤ N.multiplier a.ε * ‖x‖ := by
  simpa only [map_zero,sub_zero] using a.lipschitz eqn x 0

theorem orbit_norm (eqn : a.s.N = N) (equ : a.s.U = U) (g : G) :
    ‖U g a.next-a.next‖ ≤ N.multiplier a.ε * ‖U g a.s.w-a.s.w‖ := by
  subst N U
  exact (a.s.anchor_lipschitz a.into a.adm g).trans
    (mul_le_mul_of_nonneg_right a.adm.1.bound_multiplier (norm_nonneg _))

theorem orbit_error (eqn : a.s.N = N) (equ : a.s.U = U) (g : G)
    (small : ‖U g a.s.w-a.s.w‖ ≤ N.R^2) :
    ‖(U g a.next-a.next)-a.map (U g a.s.w-a.s.w)‖ ≤
      exp (-N.J*N.R/100) * ‖U g a.s.w-a.s.w‖ := by
  subst N U
  rw [map, add_sub_cancel]
  exact a.s.anchor_relative a.into a.adm g (small.trans a.s.N.square_T)

theorem derivative_error (eqn : a.s.N = N) (equ : a.s.U = U) (g : G)
    (small : ‖U g a.s.w-a.s.w‖ ≤ N.R^2) :
    √(hs2 (a.data.2.comp (U g).toContinuousLinearMap -
      (U g).toContinuousLinearMap.comp a.data.2)) ≤ √N.J / N.power 1144 := by
  subst N U
  rw [a.s.N.power_eq]
  exact equivariant_derivative_square a.s a.into a.adm g small

theorem ordinary_error (eqn : a.s.N = N) (h : E d) (small : ‖h‖ ≤ N.R^4) :
    ‖a.map h-a.data.2 h‖ ≤ ‖h‖^2 * (√N.J/N.power 1149) := by
  subst N
  rw [a.s.N.power_eq]
  exact ordinary a.s a.into a.adm h small

end Step

end BabaiDiameter.LogLog.Bridge
