import BabaiDiameter.LogLog.BridgeSelection

/-! Exponential moments of standardized real Gaussian projections,
including the zero direction. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

theorem exp_quarter_square :
    ∫ z, exp (z^2/4) ∂gaussianReal 0 1 = √2 := by
  have e (x : ℝ) : gaussianPDFReal 0 1 x • exp (x^2/4) =
      (√(2*π))⁻¹ * exp (-(1/4) * x^2) := by
    simp only [gaussianPDFReal_def,smul_eq_mul,NNReal.coe_one,mul_one,sub_zero,
      mul_assoc,← exp_add]
    congr 2
    ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [e]
  rw [integral_const_mul,integral_gaussian,show π / (1/4) = 2*π*2 by ring,
    sqrt_mul (by positivity : 0 ≤ 2*π),inv_mul_cancel_left₀ (by positivity)]

def direction (v z : E d) := ⟪z,v⟫ / ‖v‖

theorem direction_norm (v z : E d) : direction v z * ‖v‖ = ⟪z,v⟫ := by
  by_cases h : v = 0
  · simp [h]
  exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)

theorem direction_law {v : E d} (h : v ≠ 0) :
    (stdGaussian (E d)).map (direction v) = gaussianReal 0 1 := by
  let u := ‖v‖⁻¹ • v
  let f := InnerProductSpace.toDual ℝ (E d) u
  have n : ‖f‖ = 1 := by
    rw [show ‖f‖ = ‖u‖ from (InnerProductSpace.toDual ℝ (E d)).norm_map _]
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have e : direction v = f := by
    ext z
    change ⟪z,v⟫ / ‖v‖ = ⟪‖v‖⁻¹ • v,z⟫
    rw [real_inner_smul_left,real_inner_comm v z,div_eq_mul_inv,mul_comm]
  rw [e,IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,
    variance_dual_stdGaussian,n]
  simp

theorem direction_moment {v : E d} (h : v ≠ 0) :
    (∫ z, exp (direction v z ^ 2/4) ∂stdGaussian (E d)) = √2 := by
  rw [← exp_quarter_square,← direction_law h]
  have m : Measurable (direction v) := by unfold direction; fun_prop
  exact (integral_map (f:=fun y : ℝ => exp (y^2/4)) m.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))).symm

theorem direction_integrable (v : E d) :
    Integrable (fun z => exp (direction v z ^ 2/4)) (stdGaussian (E d)) := by
  by_cases h : v = 0
  · simp [direction,h]
  by_contra ni
  exact (sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
    ((direction_moment h).symm.trans (integral_undef ni))

theorem direction_bound (v : E d) :
    (∫ z, exp (direction v z ^ 2/4) ∂stdGaussian (E d)) ≤ √2 := by
  by_cases h : v = 0
  · simp only [h,direction,inner_zero_right,zero_div,zero_pow (by decide : 2 ≠ 0),
      exp_zero,integral_const,probReal_univ,one_smul]
    exact le_sqrt_of_sq_le (by norm_num)
  exact (direction_moment h).le

end BabaiDiameter.LogLog.Bridge
