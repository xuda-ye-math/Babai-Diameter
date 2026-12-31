import BabaiDiameter.LogLog.BridgeEnergy

/-! Translation of a bounded vector-valued integrand. The Gaussian
likelihood ratio has a quadratic remainder in `L¹`. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

def tilt (v z : E d) := exp (⟪v,z⟫ - ‖v‖^2/2)

theorem tilt_mass (v : E d) : ∫ z, tilt v z ∂stdGaussian (E d) = 1 := by
  simpa [tilt] using (translate v (measurable_const (a:=(1:ℝ)))).symm

theorem tilt_int (v : E d) : Integrable (tilt v) (stdGaussian (E d)) := by
  by_contra h
  exact one_ne_zero ((tilt_mass v).symm.trans (integral_undef h))

theorem tilt_remainder (v : E d) :
    ∫ z, ‖tilt v z - 1 - ⟪z,v⟫‖ ∂stdGaussian (E d) ≤ ‖v‖^2 := by
  let γ := stdGaussian (E d)
  have i : Integrable (fun z => ⟪z,v⟫) γ := IsGaussian.integrable_fun_id.inner_const v
  have m : (∫ z, ⟪z,v⟫ ∂γ) = 0 := by
    simp_rw [real_inner_comm v]
    rw [integral_inner IsGaussian.integrable_fun_id,integral_id_stdGaussian,inner_zero_right]
  have j : Integrable (fun z => tilt v z - 1 - ⟪z,v⟫) γ :=
    ((tilt_int v).sub (integrable_const _)).sub i
  have b (z : E d) : ‖tilt v z - 1 - ⟪z,v⟫‖ ≤ tilt v z - 1 - ⟪z,v⟫ + ‖v‖^2 := by
    rw [Real.norm_eq_abs,abs_le,real_inner_comm v]
    unfold tilt
    constructor
    · linarith only [add_one_le_exp (⟪v,z⟫ - ‖v‖^2/2)]
    · exact le_add_of_nonneg_right (sq_nonneg _)
  refine (integral_mono j.norm (j.add (integrable_const _)) b).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add j (integrable_const _),
    integral_sub ((tilt_int v).sub' (integrable_const _)) i,integral_sub (tilt_int v)
      (integrable_const _),m,tilt_mass]
  simp

variable {F : E d → E d} {R : ℝ}

theorem translate_vector (hf : Continuous F) (b : ∀ z, ‖F z‖ ≤ R) (v : E d) :
    ∫ z, F (z+v) ∂stdGaussian (E d) =
      ∫ z, tilt v z • F z ∂stdGaussian (E d) := by
  have i : Integrable (fun z => F (z+v)) (stdGaussian (E d)) :=
    (integrable_const R).mono' (hf.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun _ => b _)
  have j : Integrable (fun z => tilt v z • F z) (stdGaussian (E d)) :=
    (tilt_int v).smul_bdd R hf.aestronglyMeasurable (ae_of_all _ b)
  apply ext_inner_left ℝ
  intro u
  rw [← integral_inner i,← integral_inner j]
  simp_rw [real_inner_smul_right]
  exact translate v (show Measurable (fun z => ⟪u,F z⟫) by fun_prop)

theorem gaussian_cross_int (hf : Continuous F) (b : ∀ z, ‖F z‖ ≤ R) (v : E d) :
    Integrable (fun z => ⟪z,v⟫ • F z) (stdGaussian (E d)) :=
  (IsGaussian.integrable_fun_id.inner_const (𝕜:=ℝ) v).smul_bdd R
    hf.aestronglyMeasurable (ae_of_all _ b)

theorem translate_remainder (hf : Continuous F) (b : ∀ z, ‖F z‖ ≤ R) (v : E d) :
    ‖(∫ z, F (z+v) ∂stdGaussian (E d)) - (∫ z, F z ∂stdGaussian (E d)) -
      (∫ z, ⟪z,v⟫ • F z ∂stdGaussian (E d))‖ ≤ R * ‖v‖^2 := by
  have i : Integrable F (stdGaussian (E d)) :=
    (integrable_const R).mono' hf.aestronglyMeasurable (ae_of_all _ b)
  have j : Integrable (fun z => tilt v z • F z) (stdGaussian (E d)) :=
    (tilt_int v).smul_bdd R hf.aestronglyMeasurable (ae_of_all _ b)
  have k : Integrable (fun z => tilt v z - 1 - ⟪z,v⟫) (stdGaussian (E d)) :=
    ((tilt_int v).sub (integrable_const _)).sub (IsGaussian.integrable_fun_id.inner_const v)
  rw [translate_vector hf b,← integral_sub j i,← integral_sub (j.sub' i) (gaussian_cross_int hf b v)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tilt_remainder v)
    ((norm_nonneg (F 0)).trans (b 0)))
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (k.norm.const_mul R)
  refine ae_of_all _ fun z => ?_
  rw [show tilt v z • F z - F z - ⟪z,v⟫ • F z =
    (tilt v z - 1 - ⟪z,v⟫) • F z by rw [sub_smul,sub_smul,one_smul],norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right (b z) (norm_nonneg _)

end BabaiDiameter.LogLog.Bridge
