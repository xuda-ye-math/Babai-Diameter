import BabaiDiameter.LogLog.BridgeResolvent

/-! Spatial differentials of the inverse point and its smoothed image. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Body
variable {d : ℕ} (K : Body d) {c ε t : ℝ}

theorem solve_derivative (hc : 0 < c) (he : 0 < ε) (ht : 0 < t) (x : E d) :
    HasFDerivAt (K.solve c ε t) ((1+ε) • K.A c ε t x) x := by
  have df : HasFDerivAt (fun y => K.smooth c t y + ε • y) (K.H c ε t x) (K.solve c ε t x) :=
    (K.hasFDerivAt_smooth c ht _).fun_add ((hasFDerivAt_id _).const_smul ε)
  have dg := (K.solve_continuous hc he t).continuousAt (x:=x)
  have dh : HasFDerivAt (fun v : E d => (1+ε) • v)
      ((1+ε) • ContinuousLinearMap.id ℝ (E d)) x := (hasFDerivAt_id x).const_smul (1+ε)
  have inv : Function.LeftInverse (K.A c ε t x) (K.H c ε t x) := K.A_H hc he ht x
  have b := HasFDerivAt.of_comp_of_leftInverse dg df dh
    (Eventually.of_forall (K.solve_equation hc he t)) inv
  rwa [ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_id] at b

theorem B_derivative (hc : 0 < c) (he : 0 < ε) (ht : 0 < t) (x : E d) :
    HasFDerivAt (K.B c ε t) ((1+ε) • (K.R c ε t x).comp (K.A c ε t x)) x := by
  have b := (K.hasFDerivAt_smooth c ht _).comp x (K.solve_derivative hc he ht x)
  rw [ContinuousLinearMap.comp_smul] at b
  exact b

theorem fderiv_B (hc : 0 < c) (he : 0 < ε) (ht : 0 < t) (x : E d) :
    fderiv ℝ (K.B c ε t) x = (1+ε) • (K.R c ε t x).comp (K.A c ε t x) :=
  (K.B_derivative hc he ht x).fderiv

theorem fderiv_B_apply (hc : 0 < c) (he : 0 < ε) (ht : 0 < t) (x v : E d) :
    fderiv ℝ (K.B c ε t) x v = (1+ε) • (v - ε • K.A c ε t x v) := by
  rw [K.fderiv_B hc he ht,smul_apply,ContinuousLinearMap.comp_apply,K.R_A hc he ht]

end Body

end BabaiDiameter.LogLog.Bridge
