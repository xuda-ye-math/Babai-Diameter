import BabaiDiameter.LogLog.BridgeBessel

/-! Hilbert–Schmidt control of differences of smoothed differentials.
The first comparison allows different underlying convex bodies. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Body
variable {d : ℕ} (K : Body d) {t : ℝ}

theorem D_compare (P : Body d) (c r : ℝ) (ht : 0 < t) (x y : E d) :
    hs2 (K.D c t x-P.D r t y) ≤
      (∫ z, ‖K.V c (x+√t • z)-P.V r (y+√t • z)‖^2 ∂stdGaussian (E d)) / t := by
  let F := fun z => K.V c (x+√t • z)-P.V r (y+√t • z)
  have hf : MemLp F 2 (stdGaussian (E d)) :=
    (K.V_L2 c (affine_L2 x √t)).sub (P.V_L2 r (affine_L2 y √t))
  have mom (v : E d) : (K.first c t x - P.first r t y) v =
      ∫ z, ⟪z,v⟫ • F z ∂stdGaussian (E d) := by
    rw [sub_apply,K.first_apply,P.first_apply,
      ← integral_sub (cross_integrable (K.V_L2 c (affine_L2 x √t)) v)
        (cross_integrable (P.V_L2 r (affine_L2 y √t)) v)]
    simp only [F,smul_sub]
  rw [K.D_eq c ht x,P.D_eq r ht y,← smul_sub (√t)⁻¹ (K.first c t x) (P.first r t y),
    hs2_smul,inv_pow,sq_sqrt ht.le,
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (gaussian_bessel hf mom) ht.le

theorem D_dist {c : ℝ} (hc : 0 ≤ c) (ht : 0 < t) (x y : E d) :
    hs2 (K.D c t x-K.D c t y) ≤ c^2 * ‖x-y‖^2 / t := by
  apply (K.D_compare K c c ht x y).trans
  apply div_le_div_of_nonneg_right _ ht.le
  have i : Integrable (fun z => ‖K.V c (x+√t • z)-K.V c (y+√t • z)‖^2)
      (stdGaussian (E d)) :=
    ((K.V_L2 c (affine_L2 x √t)).sub (K.V_L2 c (affine_L2 y √t))).norm.integrable_sq
  have b (z : E d) : ‖K.V c (x+√t • z)-K.V c (y+√t • z)‖^2 ≤ c^2 * ‖x-y‖^2 := by
    simpa only [add_sub_add_right_eq_sub,mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (K.V_dist hc (x+√t • z) (y+√t • z)) 2
  exact (integral_mono i (integrable_const _) b).trans_eq (by simp)

end Body

end BabaiDiameter.LogLog.Bridge
