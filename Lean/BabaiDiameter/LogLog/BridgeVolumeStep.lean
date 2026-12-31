import BabaiDiameter.LogLog.BridgeVolumeDecay

/-! The determinant cost of one step on the current image subspace. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Volume
variable {d : ℕ} {N : Scale} {ε : ℝ} {A T : E d →L[ℝ] E d}

variable {p : ℕ}

theorem on_subspace (good : GoodDerivative N ε A)
    (too_many : exp 600 * N.J < p * log N.R)
    (W : Submodule ℝ (E d)) (hw : Module.finrank ℝ W = p) :
    (A.toLinearMap.domRestrict W).normDet^2 ≤ exp (p * (-498*ε)) := by
  obtain ⟨he,e1,T,pos,trace,eq⟩ := good
  obtain ⟨b,prod⟩ := singular_product (A.toLinearMap.domRestrict W) hw
  rw [prod]
  apply product_bound _ (fun _ => sq_nonneg _)
  have orth := b.orthonormal.comp_linearIsometry W.subtypeₗᵢ
  have sq := family_square he pos eq orth (exp_pos _) (trace.trans (trace_threshold too_many))
  exact sq.trans (mul_le_mul_of_nonneg_left (square_decay he e1) (Nat.cast_nonneg _))

theorem one_step (good : GoodDerivative N ε A)
    (too_many : exp 600 * N.J < p * log N.R) (f : E p →ₗ[ℝ] E d) :
    (A.toLinearMap.comp f).normDet^2 ≤ exp (p * (-498*ε)) * f.normDet^2 := by
  rw [LinearMap.normDet_comp, mul_pow]
  by_cases h : f.ker = ⊥
  · have hw : Module.finrank ℝ f.range = p := by
      rw [LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp h)]
      simp [E]
    exact mul_le_mul_of_nonneg_right (on_subspace good too_many _ hw) (sq_nonneg _)
  · rw [LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr h]
    simp

end Volume

end BabaiDiameter.LogLog.Bridge
