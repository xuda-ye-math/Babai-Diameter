import BabaiDiameter.LogLog.BridgeObserveMoments

/-! Shifting one sample adds half the squared shift to the mean log density. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Observation

variable {d : ℕ}

theorem tilt_positive (v z : E d) : 0 < tilt v z := exp_pos _

theorem tilt_shift_integrable (v : E d) {f : E d → ℝ} (cont : Continuous f)
    (i : Integrable (fun z => f (z+v)) (stdGaussian (E d))) :
    Integrable (fun z => tilt v z * f z) (stdGaussian (E d)) := by
  let g := fun z => ‖f z‖ + 1
  have j : 0 < ∫ z, tilt v z * g z ∂stdGaussian (E d) := by
    have m : Measurable g := by unfold g; fun_prop
    unfold tilt
    rw [← translate v m]
    unfold g
    rw [integral_add i.norm (integrable_const _),integral_const,probReal_univ,one_smul]
    exact add_pos_of_nonneg_of_pos (integral_nonneg fun _ => norm_nonneg _) zero_lt_one
  have k : Integrable (fun z => tilt v z * g z) (stdGaussian (E d)) := by
    by_contra n
    exact j.ne' (integral_undef n)
  apply k.mono' (by unfold tilt; fun_prop)
  refine ae_of_all _ fun z => ?_
  rw [norm_mul,Real.norm_of_nonneg (tilt_positive _ _).le]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (tilt_positive _ _).le

theorem log_shift {p : ℝ} (hp : 0 < p) (v z : E d) :
    log (p * tilt v (z+v)) = ⟪v,z⟫ + (log p + ‖v‖^2/2) := by
  rw [log_mul hp.ne' (tilt_positive _ _).ne',tilt,log_exp,inner_add_right,
    real_inner_self_eq_norm_sq]
  ring

theorem log_shift_int {p : ℝ} (hp : 0 < p) (v : E d) :
    Integrable (fun z => log (p * tilt v (z+v))) (stdGaussian (E d)) := by
  simp_rw [log_shift hp]
  exact (IsGaussian.integrable_fun_id.const_inner v).add (integrable_const _)

theorem log_shift_eval {p : ℝ} (hp : 0 < p) (v : E d) :
    (∫ z, log (p * tilt v (z+v)) ∂stdGaussian (E d)) = log p + ‖v‖^2/2 := by
  have h : Integrable (fun z => ⟪v,z⟫) (stdGaussian (E d)) :=
    IsGaussian.integrable_fun_id.const_inner v
  simp_rw [log_shift hp]
  rw [integral_add h (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_inner IsGaussian.integrable_fun_id, integral_id_stdGaussian, inner_zero_right,
    zero_add]

end Observation

end BabaiDiameter.LogLog.Bridge
