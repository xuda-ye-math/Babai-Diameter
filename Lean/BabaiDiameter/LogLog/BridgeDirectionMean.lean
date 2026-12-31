import BabaiDiameter.LogLog.BridgeObserve

/-! A mean value estimate in the squared norm of a finite probability law. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Perturbation
variable {d : ℕ} {ι : Type} [Fintype ι] (μ : Law ι)

theorem ex_deriv {f : ι → ℝ → ℝ} {g : ι → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (f i) (g i) t) :
    HasDerivAt (fun u => μ.ex (fun i => f i u)) (μ.ex g) t := by
  simp_rw [Law.ex_eq_sum_mass]
  exact HasDerivAt.fun_sum (fun i _ => (h i).const_mul (μ.mass i))

theorem paired_deriv {f g : ι → ℝ → E d} (a : ι → E d)
    (h : ∀ i t, HasDerivAt (f i) (g i t) t) (t : ℝ) :
    HasDerivAt (fun u => μ.ex (fun i => ⟪a i, f i u⟫))
      (μ.ex (fun i => ⟪a i,g i t⟫)) t := by
  apply ex_deriv μ (f := fun i u => ⟪a i, f i u⟫)
  intro i
  simpa only [inner_zero_left,add_zero] using
    ((hasDerivAt_const t (a i)).inner ℝ (h i t))

theorem mean_value (f g : ι → ℝ → E d) (zero : ∀ i, f i 0 = 0)
    (h : ∀ i t, HasDerivAt (f i) (g i t) t) {B : ℝ}
    (bound : ∀ t ∈ Icc (0:ℝ) 1, μ.ex (fun i => ‖g i t‖^2) ≤ B) :
    μ.ex (fun i => ‖f i 1‖^2) ≤ B := by
  let a := fun i => f i 1
  let F := fun t => μ.ex (fun i => ⟪a i,f i t⟫)
  let H := fun t => μ.ex (fun i => ⟪a i,g i t⟫)
  have der : ∀ t, HasDerivAt F (H t) t := paired_deriv μ a h
  have cont : Continuous F := continuous_iff_continuousAt.mpr fun t => (der t).continuousAt
  obtain ⟨t,ht,k⟩ := exists_hasDerivAt_eq_slope F H zero_lt_one cont.continuousOn
    (fun t _ => der t)
  simp only [F,H,a,zero,inner_zero_right,Law.ex_const,sub_zero,div_one,
    real_inner_self_eq_norm_sq] at k
  have pair (i : ι) : 2 * ⟪f i 1,g i t⟫ ≤ ‖f i 1‖^2 + ‖g i t‖^2 := by
    linarith only [real_inner_le_norm (f i 1) (g i t),sq_nonneg (‖f i 1‖-‖g i t‖)]
  have m := μ.ex_mono pair
  rw [Law.ex_const_mul,Law.ex_add,k] at m
  linarith only [m,bound t (Ioo_subset_Icc_self ht)]

end Perturbation

end BabaiDiameter.LogLog.Bridge
