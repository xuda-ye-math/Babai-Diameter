import BabaiDiameter.LogLog.GaussGainTail

/-! A pointwise likelihood estimate for events of small prior mass. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss.Gain
open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

variable {Λ : Type} [Fintype Λ] (μ : Law Λ) (A : Λ → Matrix I I ℂ)

open scoped Classical

theorem event (F : ℝ) (fp : 0 < F) (costs : ∀ i, Quantum.cost (A i) 1 ≤ F/32)
    (P : Λ → Prop) (tiny : μ.pr P ≤ exp (-(F/5))) (z : E I) :
    like μ A z * (posterior μ A z).pr P ≤
      like μ A z * (posterior μ A z).ex (fun j => penalty F (A j) z) + exp (-(F/10)) := by
  have coord (j : Λ) :
      exp (ll (A j) z) * (if P j then 1 else 0) ≤
      exp (ll (A j) z) * penalty F (A j) z + exp (F/10) * (if P j then 1 else 0) := by
    have nn : 0 ≤ exp (ll (A j) z) * penalty F (A j) z := by
      unfold penalty
      positivity
    by_cases h : P j
    · simp only [ite_eq_left h,mul_one]
      rcases le_or_gt (ll (A j) z) (F/10) with lo|hi
      · exact le_add_of_nonneg_of_le nn (exp_le_exp.mpr lo)
      · exact le_add_of_le_of_nonneg
          (le_mul_of_one_le_right (exp_pos _).le (penalty_large fp (costs j) z hi)) (exp_pos _).le
    · simpa only [ite_eq_right h,mul_zero,add_zero] using nn
  have e := μ.ex_mono coord
  rw [Law.ex_add,Law.ex_const_mul μ (exp (F/10)),← Law.pr_eq] at e
  have h := mul_le_mul_of_nonneg_left tiny (exp_pos (F/10)).le
  rw [← exp_add,show F/10+-(F/5) = -(F/10) by ring] at h
  rw [Law.pr_eq,Flow.weighted,Flow.weighted]
  exact (by simpa only [Law.ex_eq_sum_mass] using e.trans (add_le_add le_rfl h))

def collision (P : Λ → Λ → Prop) (z : E I) : ℝ :=
  (posterior μ A z).ex (fun i => (posterior μ A z).pr (P i))

theorem collision_int (P : Λ → Λ → Prop) (B : Matrix I I ℂ) :
    Integrable (collision μ A P) (law B) := by
  have hc : Continuous (collision μ A P) := by
    unfold collision
    simp_rw [Law.pr_eq,Law.ex_eq_sum_mass]
    exact continuous_finsetSum _ (fun i _ => (continuous_post_mass μ A i).mul
      (continuous_finsetSum _ (fun j _ => (continuous_post_mass μ A j).mul continuous_const)))
  apply (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
  refine Filter.Eventually.of_forall fun z => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ collision μ A P z from
    Law.ex_nonneg _ _ (fun i => Law.pr_nonneg _ _))]
  exact Law.ex_le_const _ (fun i => Law.pr_le_one _ _)

theorem weighted_collision (F : ℝ) (fp : 0 < F) (costs : ∀ i, Quantum.cost (A i) 1 ≤ F/32)
    (P : Λ → Λ → Prop) (tiny : ∀ i, μ.pr (P i) ≤ exp (-(F/5))) (z : E I) :
    like μ A z * collision μ A P z ≤
      like μ A z * (posterior μ A z).ex (fun j => penalty F (A j) z) + exp (-(F/10)) := by
  rw [collision,← Law.ex_const_mul]
  exact Law.ex_le_const _ (fun i => event μ A F fp costs (P i) (tiny i) z)

end BabaiDiameter.LogLog.Gauss.Gain
