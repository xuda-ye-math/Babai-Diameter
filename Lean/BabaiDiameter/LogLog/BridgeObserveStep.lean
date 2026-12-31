import BabaiDiameter.LogLog.BridgeObserveScore

/-! One likelihood update and exchange of a finite expectation with a Gaussian integral. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Observation

variable {d : ℕ}

theorem Source.payoff_step (S : Source d) {q : ℝ} (hq : 0 < q) (C : ℝ) (u v : E d)
    (X : Op d) {p : ℝ} (hp : 0 < p) (r : ℝ) :
    let f := fun z => payoff q C u (X+S.get z) (p * tilt v z) r
    Integrable f (stdGaussian (E d)) ∧
      payoff q C u (X+(S.shift v).mean) p (r+S.cost q C v) ≤
        ∫ z, f z ∂stdGaussian (E d) := by
  intro f
  have eq : f = fun z => tilt v z * S.test q C u v X p r z := by
    funext z
    unfold f payoff test
    rw [← mul_assoc,mul_comm (tilt v z)]
  rw [eq]
  have cont := S.test_cont q C u v X hp r
  exact ⟨tilt_shift_integrable v cont (S.test_shift_int q C u v X hp r),
    (S.test_shift_bound hq C u v X hp r).trans_eq (translate v cont.measurable)⟩

theorem average_step {ι : Type} [Fintype ι] (μ : Law ι)
    (f : ι → ℝ) (F : ι → E d → ℝ) (C : ℝ)
    (one : ∀ i, Integrable (F i) (stdGaussian (E d)) ∧
      f i ≤ ∫ z, F i z ∂stdGaussian (E d))
    (all : ∀ z, μ.ex (fun i => F i z) ≤ C) : μ.ex f ≤ C := by
  have k (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) := (one i).1.const_mul (μ.mass i)
  apply (μ.ex_mono (fun i => (one i).2)).trans
  rw [Law.ex_eq_sum_mass]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ k]
  have a := integral_mono (integrable_finsetSum _ k) (integrable_const C)
    (fun z => (μ.ex_eq_sum_mass _).symm.le.trans (all z))
  rwa [integral_const,probReal_univ,one_smul] at a

end Observation

end BabaiDiameter.LogLog.Bridge
