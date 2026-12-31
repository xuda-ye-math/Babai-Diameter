import BabaiDiameter.LogLog.BridgeColumn
import BabaiDiameter.LogLog.BridgeTiltLaw

/-! Select a half-mass set of small deviations, including the case of zero variance. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Column
variable {ι : Type} [Fintype ι] {d : ℕ}

theorem half_mass (μ : Law ι) (pos : ∀ i, 0 < μ.mass i)
    (b : ι → E d) {r : ℝ} (bound : μ.ex (fun i => ‖b i‖^2) ≤ r) :
    ∃ S : Finset ι, 1/2 ≤ μ.pr (fun i => i ∈ S) ∧ ∀ i ∈ S, ‖b i‖ ≤ 2*√r := by
  classical
  have rn := (μ.ex_nonneg _ (fun i => sq_nonneg ‖b i‖)).trans bound
  rcases rn.eq_or_lt with h | h
  · refine ⟨Finset.univ,by simp only [Finset.mem_univ,μ.pr_true]; norm_num,fun i _ => ?_⟩
    have k := (μ.mass_mul_le_ex (fun j => sq_nonneg ‖b j‖) i).trans bound
    rw [← h] at k
    have z := nonpos_of_mul_nonpos_right k (pos i)
    have u := le_sqrt_of_sq_le z
    rw [← h,sqrt_zero,mul_zero]
    exact u.trans_eq sqrt_zero
  let S := Finset.univ.filter (fun i => ‖b i‖ ≤ 2*√r)
  refine ⟨S,?_,fun i hi => (Finset.mem_filter.mp hi).2⟩
  have k (i : ι) : 2*r * (1 - (if i ∈ S then 1 else 0)) ≤ ‖b i‖^2 := by
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi,sub_self,mul_zero]
      exact sq_nonneg _
    · have e : 2*√r ≤ ‖b i‖ :=
        le_of_not_ge (fun u => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u⟩))
      have a := pow_le_pow_left₀ (by positivity) e 2
      rw [mul_pow,sq_sqrt h.le] at a
      rw [ite_eq_right hi]
      linarith only [a,h]
  have a := (μ.ex_mono k).trans bound
  rw [Law.ex_const_mul,Law.ex_sub,Law.ex_const,← μ.pr_eq] at a
  apply le_of_mul_le_mul_left _ h
  linarith only [a]

end Column

end BabaiDiameter.LogLog.Bridge
