import BabaiDiameter.LogLog.PackingBalanceCost

/-! The Euler equations yield positive scaling factors for a symmetric kernel. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Balance
open Real Finset
open scoped Classical

variable {I : Type} [Fintype I] (p : Law I) (Q : I → I → ℝ)

private theorem derivative (symm : ∀ i j, Q i j = Q j i)
    (t : I → ℝ) (best : ∀ u, cost p Q t ≤ cost p Q u) (i : I) :
    (∑ j, term p Q t i j) = p.mass i := by
  let e (j : I) : ℝ := if j = i then 1 else 0
  let z (x : ℝ) (j : I) := t j + e j * x
  have z0 : z 0 = t := by ext; simp [z]
  have dz (j : I) : HasDerivAt (fun x => z x j) (e j) 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0:ℝ)).const_mul (e j)).const_add (t j)
  have pair (j l : I) : HasDerivAt (fun x => term p Q (z x) j l)
      (term p Q t j l * (e j + e l)) 0 := by
    refine (((dz j).fun_add (dz l)).exp.const_mul (p.mass j * p.mass l * Q j l)).congr_deriv ?_
    rw [z0,← mul_assoc]
    rfl
  have lin (j : I) : HasDerivAt (fun x => 2*p.mass j*z x j) (2*p.mass j*e j) 0 :=
    (dz j).const_mul _
  have der : HasDerivAt (fun x => cost p Q (z x))
      ((∑ j, ∑ l, term p Q t j l * (e j + e l)) - ∑ j, 2*p.mass j*e j) 0 := by
    unfold cost
    apply HasDerivAt.fun_sub
    · apply HasDerivAt.fun_sum
      intro j _
      apply HasDerivAt.fun_sum
      exact fun l _ => pair j l
    · apply HasDerivAt.fun_sum
      exact fun j _ => lin j
  have localMin : IsLocalMin (fun x => cost p Q (z x)) 0 := by
    apply Filter.Eventually.of_forall
    intro x
    change cost p Q (z 0) ≤ cost p Q (z x)
    rw [z0]
    exact best (z x)
  have h := localMin.hasDerivAt_eq_zero der
  have same (j : I) : term p Q t j i = term p Q t i j := by
    unfold term
    rw [symm j i,add_comm,mul_comm (p.mass j)]
  simp only [mul_add,sum_add_distrib] at h
  rw [sum_comm] at h
  simp only [e,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,↓reduceIte,same] at h
  linarith only [h]

theorem scale (pp : ∀ i, 0 < p.mass i) (nn : ∀ i j, 0 ≤ Q i j)
    (diag : ∀ i, Q i i = 1) (symm : ∀ i j, Q i j = Q j i) :
    ∃ b : I → ℝ, (∀ i, 0 < b i) ∧ ∀ i, b i * p.ex (fun j => Q i j * b j) = 1 := by
  obtain ⟨t,best⟩ := minimum p Q pp nn diag
  refine ⟨fun i => exp (t i),fun i => exp_pos _,fun i => ?_⟩
  apply mul_left_cancel₀ (pp i).ne'
  rw [mul_one]
  refine Eq.trans ?_ (derivative p Q symm t best i)
  rw [Law.ex_eq_sum_mass,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  unfold term
  rw [exp_add]
  ring

end BabaiDiameter.LogLog.Packing.Balance
