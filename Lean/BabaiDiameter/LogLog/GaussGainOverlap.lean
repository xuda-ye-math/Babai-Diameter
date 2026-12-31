import BabaiDiameter.LogLog.GaussGainPoint

/-! Posterior overlap for rare relations under a bounded Gaussian cost. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss
open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

variable {Λ : Type} [Fintype Λ] (μ : Law Λ) (A : Λ → Matrix I I ℂ)

open Gain

theorem overlap {K F : ℝ} (big : 10^30 ≤ K) (large : K^80 ≤ F)
    (dim : (Fintype.card I:ℝ) ≤ F) (pd : ∀ i, (A i).PosDef)
    (hi : ∀ i, A i ≤ (1000*K) • (1:Matrix I I ℂ))
    (costs : ∀ i, Quantum.cost (A i) 1 ≤ F/32) (P : Λ → Λ → Prop)
    (tiny : ∀ i, μ.pr (P i) ≤ Real.exp (-(F/5))) :
    obs μ A (fun z => (posterior μ A z).ex (fun i => (posterior μ A z).pr (P i))) ≤ 1/K^40 := by
  have kp : 0 < K := by linarith only [big]
  have fp : 0 < F := lt_of_lt_of_le (by positivity) large
  obtain ⟨ci,ce⟩ := Flow.mixture μ A pd (collision μ A P)
    (fun i => collision_int μ A P (A i))
  obtain ⟨pi,pe⟩ := Flow.change μ A (stdGaussian (E I)) (fun i => law (A i))
    id measurable_id (fun i => density (pd i)) (fun i => penalty F (A i))
    (fun i => penalty_int (pd i) F)
  have cc : Integrable (fun _ => exp (-(F/10))) (stdGaussian (E I)) := integrable_const _
  have e := integral_mono ci (pi.add cc) (weighted_collision μ A F fp costs P tiny)
  simp only [Pi.add_apply] at e
  rw [integral_add pi cc,ce,pe] at e
  simp only [integral_const,probReal_univ,one_smul] at e
  refine e.trans ((add_le_add ?_ le_rfl).trans (tail_cost big large))
  refine μ.ex_le_const fun i => ?_
  rw [penalty_value (pd i)]
  exact mul_le_mul_of_nonneg_left (fluctuation big dim (pd i) (hi i)) (sq_nonneg _)

end BabaiDiameter.LogLog.Gauss
