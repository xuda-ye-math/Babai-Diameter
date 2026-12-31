import BabaiDiameter.LogLog.GaussBaseFourth
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Variance of a real self-adjoint quadratic form under the standard Gaussian. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss
open Real ProbabilityTheory MeasureTheory
open scoped InnerProductSpace

variable {J : Type} [Fintype J]

private theorem diag_variance (a : J → ℝ) :
    Var[fun x : J → ℝ => ∑ j, a j*(x j)^2; Measure.pi (fun _ => gaussianReal 0 1)] =
      2 * ∑ j, (a j)^2 := by
  let Y (j : J) (r : ℝ) := a j * r^2
  have m (j : J) : MemLp (Y j) 2 (gaussianReal 0 1) := square_mem.const_mul _
  have v := variance_sum_pi (μ := fun _ : J => gaussianReal 0 1) (X := Y) m
  have e : (fun x : J → ℝ => ∑ j, a j*(x j)^2) = ∑ j, fun x : J → ℝ => Y j (x j) := by
    ext x
    simp only [Finset.sum_apply,Y]
  rw [e,v,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold Y
  rw [variance_const_mul (a j) (fun r : ℝ => r^2),square_variance,mul_comm]

private theorem diag_integral (a : J → ℝ) :
    (∫ x : J → ℝ, ∑ j, a j*(x j)^2 ∂Measure.pi (fun _ => gaussianReal 0 1)) = ∑ j, a j := by
  let p := fun _ : J => gaussianReal 0 1
  have e (j : J) : (∫ x, (x j)^2 ∂Measure.pi p) = 1 := by
    have m := measurePreserving_eval p j
    have eq := integral_map (μ := Measure.pi p) m.measurable.aemeasurable
      (f := fun x : ℝ => x^2) (by fun_prop)
    rw [m.map_eq] at eq
    exact eq.symm.trans second_standard
  rw [integral_finsetSum]
  case hf =>
    intro j _
    exact ((measurePreserving_eval p j).integrable_comp_of_integrable
      (square_mem.integrable (by norm_num))).const_mul _
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul,e,mul_one]

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private theorem diag_form (L : X →ₗ[ℝ] X) (e : OrthonormalBasis J ℝ X) (a : J → ℝ)
    (eigen : ∀ j, L (e j) = a j • e j) (x : J → ℝ) :
    ⟪∑ i, x i • e i,L (∑ i, x i • e i)⟫_ℝ = ∑ i, a i * (x i)^2 := by
  rw [map_sum,inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,eigen,real_inner_smul_right,real_inner_smul_right,
    e.orthonormal.inner_left_fintype,conj_trivial]
  ring

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

theorem symmetric_variance (L : X →ₗ[ℝ] X) (symm : L.IsSymmetric) :
    Var[fun z => ⟪z,L z⟫_ℝ; stdGaussian X] =
      2 * (∫ z, ⟪z,L (L z)⟫_ℝ ∂stdGaussian X) := by
  let J := Fin (Module.finrank ℝ X)
  let e : OrthonormalBasis J ℝ X := symm.eigenvectorBasis rfl
  let a : J → ℝ := symm.eigenvalues rfl
  have eigen (j : J) : L (e j) = a j • e j := symm.apply_eigenvectorBasis rfl j
  let F (x : J → ℝ) := ∑ i, x i • e i
  have quad (x : J → ℝ) : ⟪F x,L (L (F x))⟫_ℝ = ∑ i, (a i)^2*(x i)^2 := by
    refine diag_form (L.comp L) e (fun i => (a i)^2) ?_ x
    intro i
    rw [LinearMap.comp_apply,eigen,map_smul,eigen,smul_smul,sq]
  have one : (fun z => ⟪z,L z⟫_ℝ) ∘ F = (fun x => ∑ i, a i*(x i)^2) := by
    exact funext (diag_form L e a eigen)
  have mf : Measurable F := by unfold F; fun_prop
  have ml : Measurable L := L.continuous_of_finiteDimensional.measurable
  rw [stdGaussian_eq_map_pi_orthonormalBasis e,variance_map (by fun_prop) mf.aemeasurable,
    integral_map mf.aemeasurable (by fun_prop),one,diag_variance]
  simp only [quad]
  rw [diag_integral]

end BabaiDiameter.LogLog.Gauss
