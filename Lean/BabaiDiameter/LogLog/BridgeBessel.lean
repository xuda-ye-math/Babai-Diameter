import BabaiDiameter.LogLog.BridgeHeat

/-! Bessel's inequality for vector-valued Gaussian integrands, obtained
by subtracting the linear projection in `L²`. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

def hs2 (A : E d →L[ℝ] E d) := ∑ i, ‖A (EuclideanSpace.single i 1)‖^2

theorem hs2_smul (a : ℝ) (A : E d →L[ℝ] E d) : hs2 (a • A) = a^2 * hs2 A := by
  simp only [hs2,smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Finset.mul_sum]

theorem hs2_nonneg (A : E d →L[ℝ] E d) : 0 ≤ hs2 A :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

variable {F : E d → E d} {A : E d →L[ℝ] E d}

theorem cross_integrable (hf : MemLp F 2 (stdGaussian (E d))) (v : E d) :
    Integrable (fun z => ⟪z,v⟫ • F z) (stdGaussian (E d)) := by
  have h : MemLp (fun z => ⟪z,v⟫) 2 (stdGaussian (E d)) :=
    IsGaussian.memLp_two_id.inner_const v
  apply (h.norm.integrable_mul hf.norm).mono'
    (h.aestronglyMeasurable.smul hf.aestronglyMeasurable)
  exact ae_of_all _ fun z => (norm_smul (⟪z,v⟫ : ℝ) (F z)).le

theorem cross_id (v : E d) :
    (∫ z, ⟪z,v⟫ • z ∂stdGaussian (E d)) = v := by
  apply ext_inner_left ℝ
  intro w
  have c := covarianceBilin_apply (μ:=stdGaussian (E d)) IsGaussian.memLp_two_id v w
  rw [covarianceBilin_stdGaussian,innerSL_apply_apply] at c
  simp only [id_eq,integral_id_stdGaussian,sub_zero] at c
  have j : Integrable (fun z => ⟪z,v⟫ • z) (stdGaussian (E d)) :=
    cross_integrable IsGaussian.memLp_two_id v
  rw [← integral_inner j,real_inner_comm v w,c]
  simp_rw [real_inner_smul_right,real_inner_comm v]

theorem cross_linear (A : E d →L[ℝ] E d) (v : E d) :
    A v = ∫ z, ⟪z,v⟫ • A z ∂stdGaussian (E d) := by
  have j : Integrable (fun z => ⟪z,v⟫ • z) (stdGaussian (E d)) :=
    cross_integrable IsGaussian.memLp_two_id v
  simp_rw [← map_smul, A.integral_comp_comm j,cross_id]

theorem hs2_integral (hf : MemLp F 2 (stdGaussian (E d)))
    (mom : ∀ v, A v = ∫ z, ⟪z,v⟫ • F z ∂stdGaussian (E d)) :
    (∫ z, ⟪A z,F z⟫ ∂stdGaussian (E d)) = hs2 A := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let g (i : Fin d) (z : E d) := ⟪A (e i),⟪z,e i⟫ • F z⟫
  have ig (i : Fin d) : Integrable (g i) (stdGaussian (E d)) :=
    (cross_integrable hf (e i)).const_inner (A (e i))
  have eq (z : E d) : ⟪A z,F z⟫ = ∑ i, g i z := by
    have e' := congrArg A (e.sum_repr' z)
    rw [map_sum] at e'
    rw [← e',sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,real_inner_smul_left,real_inner_comm z (e i)]
    exact (real_inner_smul_right _ _ _).symm
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _ => ig i)]
  unfold hs2
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold g
  rw [integral_inner (cross_integrable hf (e i)),← mom,real_inner_self_eq_norm_sq]
  rw [show e i = EuclideanSpace.single i 1 from EuclideanSpace.basisFun_apply _ _ _]

theorem hs2_gaussian (A : E d →L[ℝ] E d) :
    (∫ z, ‖A z‖^2 ∂stdGaussian (E d)) = hs2 A := by
  simp_rw [← real_inner_self_eq_norm_sq]
  exact hs2_integral (IsGaussian.memLp_two_id.continuousLinearMap_comp A) (cross_linear A)

theorem gaussian_bessel (hf : MemLp F 2 (stdGaussian (E d)))
    (mom : ∀ v, A v = ∫ z, ⟪z,v⟫ • F z ∂stdGaussian (E d)) :
    hs2 A ≤ ∫ z, ‖F z‖^2 ∂stdGaussian (E d) := by
  have ha : MemLp (fun z => A z) 2 (stdGaussian (E d)) :=
    IsGaussian.memLp_two_id.continuousLinearMap_comp A
  have i := ha.norm.integrable_sq
  have j := (int_inner ha hf).const_mul 2
  have h : 0 ≤ ∫ z, ‖A z-F z‖^2 ∂stdGaussian (E d) := integral_nonneg fun _ => sq_nonneg _
  simp_rw [norm_sub_sq_real] at h
  rw [integral_add (i.sub' j) hf.norm.integrable_sq,integral_sub i j,integral_const_mul,
    hs2_integral hf mom,hs2_gaussian] at h
  linarith only [h]

end BabaiDiameter.LogLog.Bridge
