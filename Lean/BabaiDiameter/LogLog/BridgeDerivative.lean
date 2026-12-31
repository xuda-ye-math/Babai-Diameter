import BabaiDiameter.LogLog.BridgeTilt

/-! Differentiating the smoothed projection by translating the Gaussian.
The integrated remainder is uniform over centers. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

def gaussianCross {F : E d → E d} {R : ℝ} (hf : Continuous F) (b : ∀ z, ‖F z‖ ≤ R) :
    E d →L[ℝ] E d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ∫ z, ⟪z,v⟫ • F z ∂stdGaussian (E d)
      map_add' := by
        intro x y
        simp_rw [inner_add_right,add_smul]
        exact integral_add (gaussian_cross_int hf b x) (gaussian_cross_int hf b y)
      map_smul' := by
        intro c x
        simp only [real_inner_smul_right,mul_smul,integral_smul,RingHom.id_apply] }

namespace Body

variable (K : Body d) {t : ℝ}

theorem V_sample (c t : ℝ) (x : E d) :
    Continuous (fun z => K.V c (x+√t • z)) := (K.V_continuous c).comp (by fun_prop)

def first (c t : ℝ) (x : E d) :=
  gaussianCross (K.V_sample c t x) (fun _ => K.V_le _ _)

theorem first_apply (c t : ℝ) (x v : E d) :
    K.first c t x v = ∫ z, ⟪z,v⟫ • K.V c (x+√t • z) ∂stdGaussian (E d) := rfl

theorem smooth_remainder (c : ℝ) (ht : 0 < t) (x v : E d) :
    ‖K.smooth c t (x+v) - K.smooth c t x - (√t)⁻¹ • K.first c t x v‖ ≤
      (K.radius * (√t)⁻¹ ^ 2) * ‖v‖^2 := by
  have a := translate_remainder (K.V_sample c t x) (fun _ => K.V_le _ _) ((√t)⁻¹ • v)
  have eq (z : E d) : x + √t • (z + (√t)⁻¹ • v) = x + v + √t • z := by
    rw [smul_add,smul_inv_smul₀ (sqrt_pos.mpr ht).ne']
    abel
  simp only [eq,← K.first_apply,map_smul,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _)),mul_pow,← mul_assoc] at a
  exact a

theorem smooth_derivative (c : ℝ) (ht : 0 < t) (x : E d) :
    HasFDerivAt (K.smooth c t) ((√t)⁻¹ • K.first c t x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  exact quadratic_remainder _ (K.smooth_remainder c ht x)

theorem D_eq (c : ℝ) (ht : 0 < t) (x : E d) :
    K.D c t x = (√t)⁻¹ • K.first c t x := (K.smooth_derivative c ht x).fderiv

theorem hasFDerivAt_smooth (c : ℝ) (ht : 0 < t) (x : E d) :
    HasFDerivAt (K.smooth c t) (K.D c t x) x := by
  rw [K.D_eq c ht x]
  exact K.smooth_derivative c ht x

theorem D_norm {c : ℝ} (hc : 0 ≤ c) (t : ℝ) (x : E d) : ‖K.D c t x‖ ≤ c := by
  apply norm_fderiv_le_of_lip' ℝ hc
  exact Eventually.of_forall fun y => K.smooth_dist hc t y x

end Body

end BabaiDiameter.LogLog.Bridge
