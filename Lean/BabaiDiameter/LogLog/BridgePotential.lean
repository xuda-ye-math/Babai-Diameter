import BabaiDiameter.LogLog.BridgeProjection
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! The regularized support function and its quadratic tangent estimate. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

theorem quadratic_remainder {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    {f : F → G} (C : ℝ) (h : ∀ v, ‖f v‖ ≤ C * ‖v‖^2) :
    f =o[𝓝 0] fun v => v := by
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have t : Tendsto (fun v : F => C * ‖v‖) (𝓝 0) (𝓝 0) := by
    have cont : Continuous (fun v : F => C * ‖v‖) := by fun_prop
    simpa only [norm_zero,mul_zero] using cont.tendsto 0
  filter_upwards [t.eventually (gt_mem_nhds hε)] with v hv
  refine (h v).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hv.le (norm_nonneg _)

namespace Body

variable {d : ℕ} (K : Body d) {c : ℝ}

def phi (c : ℝ) (x : E d) := ⟪x,K.V c x⟫ - ‖K.V c x‖^2/(2*c)

theorem phi_max (hc : 0 < c) (x : E d) {p : E d} (hp : p ∈ K.carrier) :
    ⟪x,p⟫ - ‖p‖^2/(2*c) ≤ K.phi c x := by
  have a : ⟪c • x-K.V c x,p-K.V c x⟫ ≤ 0 := K.proj_ineq _ _ hp
  rw [inner_sub_left,real_inner_smul_left,inner_sub_right,inner_sub_right,
    real_inner_self_eq_norm_sq] at a
  have b := sq_nonneg ‖p-K.V c x‖
  rw [norm_sub_sq_real,real_inner_comm (K.V c x) p] at b
  unfold phi
  field_simp
  linarith only [a,b]

theorem phi_lower (hc : 0 < c) (x v : E d) :
    ⟪K.V c x,v⟫ ≤ K.phi c (x+v)-K.phi c x := by
  have a := K.phi_max hc (x+v) (K.V_mem c x)
  rw [inner_add_left,real_inner_comm (K.V c x) v] at a
  unfold phi at *
  linarith only [a]

theorem phi_upper (hc : 0 < c) (x v : E d) :
    K.phi c (x+v)-K.phi c x ≤ ⟪K.V c (x+v),v⟫ := by
  have a := K.phi_lower hc (x+v) (-v)
  rw [add_neg_cancel_right,inner_neg_right] at a
  linarith only [a]

theorem phi_remainder (hc : 0 < c) (x v : E d) :
    ‖K.phi c (x+v) - K.phi c x - ⟪K.V c x,v⟫‖ ≤ c * ‖v‖^2 := by
  have a := (real_inner_le_norm (K.V c (x+v)-K.V c x) v).trans
    (mul_le_mul_of_nonneg_right (K.V_dist hc.le _ _) (norm_nonneg _))
  rw [inner_sub_left,add_sub_cancel_left] at a
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (K.phi_lower hc x v))]
  linarith only [a,K.phi_upper hc x v]

end Body

end BabaiDiameter.LogLog.Bridge
