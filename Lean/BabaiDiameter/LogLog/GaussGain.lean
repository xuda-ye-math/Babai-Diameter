import BabaiDiameter.LogLog.GaussGainOverlap
import BabaiDiameter.LogLog.GaussGainBound

/-! Comparing the Gaussian cost against two references indexed by a pair of labels. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss
open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

variable {Λ : Type} [Fintype Λ] (μ : Law Λ) (A : Λ → Matrix I I ℂ)

open Gain

theorem Gain.reference_integral {G : Type} (B : Finset G) (ne : B.Nonempty)
    (T : G → Matrix I I ℂ) (tp : ∀ z, (T z).PosDef) :
    Integrable (reference B T) (stdGaussian (E I)) ∧
    (∫ z, reference B T z ∂stdGaussian (E I)) = 1 := by
  have single (g : G) : Integrable (fun z => exp (ll (T g)⁻¹ z)) (stdGaussian (E I)) ∧
      (∫ z, exp (ll (T g)⁻¹ z) ∂stdGaussian (E I)) = 1 := by
    have e := Flow.one_int (Law.pure ()) (fun _ => (T g)⁻¹) (fun _ => (tp g).inv)
    unfold like at e
    simpa only [Law.ex_const] using e
  have hi := fun g (_ : g ∈ B) => (single g).1
  refine ⟨(integrable_finsetSum B hi).div_const _,?_⟩
  unfold reference
  rw [integral_div,integral_finsetSum B hi]
  simp only [fun g => (single g).2,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact div_self (Nat.cast_pos.mpr (Finset.card_pos.mpr ne)).ne'

theorem gain {G : Type} (H Y : Λ → G)
    (inj : Function.Injective (fun i => (H i,Y i))) (B : Finset G)
    (endpoints : ∀ i, H i ∈ B ∧ Y i ∈ B) (pd : ∀ i, (A i).PosDef)
    (T : G → Matrix I I ℂ) (tp : ∀ z, (T z).PosDef)
    (uniform : ∀ i, μ.mass i = 1/(Fintype.card Λ:ℝ)) :
    μ.ex (fun i => Quantum.cost (A i) 1 - Quantum.cost (A i) (T (H i)) -
      Quantum.cost (A i) (T (Y i))) ≤
    2*Real.log (B.card:ℝ)-Real.log (Fintype.card Λ:ℝ) + obs μ A (fun z => Real.log (like μ A z)) := by
  obtain ⟨bi,be⟩ := Flow.change μ A (stdGaussian (E I)) (fun i => law (A i))
    id measurable_id (fun i => density (pd i))
    (fun i => benefit (A i) (T (H i)) (T (Y i))) (fun _ => benefit_int _ _ _)
  obtain ⟨li,le⟩ := Flow.mixture μ A pd _ (fun i => Flow.log_int μ A (A i))
  obtain ⟨ai,ae⟩ := Flow.one_int μ A pd
  obtain ⟨ri,re⟩ := reference_integral B (labels_nonempty H Y B endpoints μ) T tp
  have ci := ai.const_mul (2*log (B.card:ℝ)-log (Fintype.card Λ:ℝ)-2)
  have h := integral_mono bi ((ci.add li).add (ri.const_mul 2)) (bound μ A H Y inj B endpoints T uniform)
  have cj : Integrable (fun x =>
      (2*log (B.card:ℝ)-log (Fintype.card Λ:ℝ)-2)*like μ A x +
        like μ A x*log (like μ A x)) (stdGaussian (E I)) := ci.add li
  simp only [Pi.add_apply] at h
  rw [integral_add cj (ri.const_mul 2),be] at h
  rw [integral_add ci li,integral_const_mul,integral_const_mul,le,ae,re] at h
  simp_rw [fun i => benefit_mean (pd i) (tp (H i)) (tp (Y i))] at h
  linarith only [h]

end BabaiDiameter.LogLog.Gauss
