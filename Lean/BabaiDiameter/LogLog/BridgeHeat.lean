import BabaiDiameter.LogLog.BridgePositive
import Mathlib.Analysis.InnerProductSpace.Trace

/-! The Gaussian trace formula and the heat equation. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

theorem cross_trace {F : E d → E d} {R : ℝ} (hf : Continuous F) (b : ∀ z, ‖F z‖ ≤ R) :
    LinearMap.trace ℝ (E d) (gaussianCross hf b).toLinearMap =
      ∫ z, ⟪F z,z⟫ ∂stdGaussian (E d) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let g (i : Fin d) (z : E d) := ⟪e i,⟪z,e i⟫ • F z⟫
  have ig (i : Fin d) : Integrable (g i) (stdGaussian (E d)) :=
    (gaussian_cross_int hf b (e i)).const_inner (e i)
  have eq (z : E d) : ⟪F z,z⟫ = ∑ i, g i z := by
    rw [real_inner_comm z (F z),← e.sum_inner_mul_inner z (F z)]
    simp only [g,real_inner_smul_right]
  simp_rw [eq]
  rw [LinearMap.trace_eq_sum_inner _ e,integral_finsetSum _ (fun i _ => ig i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (integral_inner (gaussian_cross_int hf b (e i)) (e i)).symm

namespace Body
variable (K : Body d) {c t : ℝ}

theorem D_trace (c : ℝ) (ht : 0 < t) (x : E d) :
    LinearMap.trace ℝ (E d) (K.D c t x).toLinearMap =
      (√t)⁻¹ * (∫ z, ⟪K.V c (x+√t • z),z⟫ ∂stdGaussian (E d)) := by
  rw [K.D_eq c ht x]
  change LinearMap.trace ℝ (E d) ((√t)⁻¹ • (K.first c t x).toLinearMap) = _
  rw [map_smul,smul_eq_mul,first,cross_trace]

theorem energy_derivative (hc : 0 < c) (ht : 0 < t) (x : E d) :
    HasDerivAt (fun s => K.energy c s x)
      (LinearMap.trace ℝ (E d) (K.D c t x).toLinearMap / 2) t := by
  rw [K.D_trace c ht x]
  convert K.derivative_time hc ht x using 1
  rw [one_div,mul_inv]
  ring

end Body

end BabaiDiameter.LogLog.Bridge
