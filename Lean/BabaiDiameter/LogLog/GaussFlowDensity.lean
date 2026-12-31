import BabaiDiameter.LogLog.GaussFlowDefs
import BabaiDiameter.LogLog.GaussBaseMean
import BabaiDiameter.LogLog.GaussBaseDensity

/-! Integrating posterior averages against the original finite Gaussian mixture. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss

open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

variable {Λ : Type} [Fintype Λ] (μ : Law Λ) (A : Λ → Matrix I I ℂ)

namespace Flow

theorem weighted (z : E I) (v : Λ → ℝ) :
    like μ A z * (posterior μ A z).ex v =
      ∑ i, μ.mass i * (exp (ll (A i) z) * v i) := by
  rw [Law.ex_eq_sum_mass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [post_mass,←mul_assoc,mul_div_cancel₀ _ (like_pos μ A z).ne',mul_assoc]

theorem change {X : Type} [MeasurableSpace X] (ν : Measure X)
    (νi : Λ → Measure X) (z : X → E I) (mz : Measurable z)
    (den : ∀ i, νi i = ν.withDensity (fun x => ENNReal.ofReal (exp (ll (A i) (z x)))))
    (F : Λ → X → ℝ) (h : ∀ i, Integrable (F i) (νi i)) :
    Integrable (fun x => like μ A (z x)*(posterior μ A (z x)).ex (fun i => F i x)) ν ∧
    (∫ x, like μ A (z x)*(posterior μ A (z x)).ex (fun i => F i x) ∂ν) =
      μ.ex (fun i => ∫ x, F i x ∂νi i) := by
  let d (i : Λ) (x : X) := ENNReal.ofReal (exp (ll (A i) (z x)))
  let g (i : Λ) (x : X) := μ.mass i * (exp (ll (A i) (z x)) * F i x)
  have meas (i : Λ) : Measurable (d i) :=
    (((continuous_ll _).measurable.comp mz).exp).ennreal_ofReal
  have fin (i : Λ) : ∀ᵐ x ∂ν, d i x < ⊤ := Filter.Eventually.of_forall (fun _ =>
    ENNReal.ofReal_lt_top)
  have gi (i : Λ) (_ : i ∈ Finset.univ) : Integrable (g i) ν := by
    have b := h i
    rw [den] at b
    have k := (integrable_withDensity_iff_integrable_smul' (meas i) (fin i)).mp b
    simp only [d,ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul] at k
    exact k.const_mul _
  simp only [weighted]
  refine ⟨integrable_finsetSum _ gi,?_⟩
  rw [integral_finsetSum _ gi,Law.ex_eq_sum_mass]
  apply Finset.sum_congr rfl
  intro i _
  rw [den,integral_withDensity_eq_integral_toReal_smul (meas i) (fin i)]
  simp only [g,d,ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul,integral_const_mul]

theorem mixture (pd : ∀ i, (A i).PosDef) (F : E I → ℝ)
    (h : ∀ i, Integrable F (law (A i))) :
    Integrable (fun z => like μ A z * F z) (stdGaussian (E I)) ∧
      (∫ z, like μ A z * F z ∂stdGaussian (E I)) = obs μ A F := by
  have k := change μ A (stdGaussian (E I)) (fun i => law (A i)) id measurable_id
    (fun i => density (pd i)) (fun _ => F) h
  simpa only [id_eq,Law.ex_const,obs] using k

end Flow

namespace Flow

abbrev pair (B : Matrix I I ℂ) := (law B).prod (stdGaussian (E I))

theorem posterior_compare (pd : ∀ i, (A i).PosDef)
    (F : Λ → E I × E I → ℝ) (G : E I × E I → ℝ)
    (fi : ∀ i, Integrable (F i) (pair (A i))) (gi : ∀ i, Integrable G (pair (A i)))
    (ineq : ∀ p, (posterior μ A p.1).ex (fun i => F i p) ≤ G p) :
    μ.ex (fun i => ∫ p, F i p ∂pair (A i)) ≤ μ.ex (fun i => ∫ p, G p ∂pair (A i)) := by
  let ν := (stdGaussian (E I)).prod (stdGaussian (E I))
  have den (i : Λ) :
      pair (A i) = ν.withDensity (fun p => ENNReal.ofReal (exp (ll (A i) p.1))) := by
    rw [pair,density (pd i),prod_withDensity_left (by fun_prop)]
  obtain ⟨fl,fe⟩ := change μ A ν (fun i => pair (A i)) Prod.fst measurable_fst den F fi
  obtain ⟨gl,ge⟩ := change μ A ν (fun i => pair (A i)) Prod.fst measurable_fst den
    (fun _ => G) gi
  rw [←fe,←ge]
  apply integral_mono fl gl
  intro p
  simp only [Law.ex_const]
  exact mul_le_mul_of_nonneg_left (ineq p) (like_pos μ A _).le

end Flow

end BabaiDiameter.LogLog.Gauss
