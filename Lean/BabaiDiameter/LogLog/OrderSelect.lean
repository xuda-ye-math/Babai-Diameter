import BabaiDiameter.LogLog.OrderBenefit

/-! Restrict a uniform prior to the regular pairs. The cost of this
restriction is at most one in the information inequality. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Orders
open Real Matrix Gauss MeasureTheory
open scoped Classical ComplexOrder MatrixOrder

variable {G I J Λ : Type} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype Λ] {K F d : ℝ} {t : ℕ}

theorem uniform_pr (μ : Law Λ) (prob : ∀ i, μ.mass i = 1/(Fintype.card Λ:ℝ))
    (D : Λ → Prop) :
    μ.pr D = (Fintype.card {i // D i}:ℝ) / Fintype.card Λ := by
  rw [Law.pr_eq_sum,Fintype.card_subtype]
  simp only [prob,Finset.sum_const,nsmul_eq_mul,mul_one_div]

theorem select (μ : Law Λ) (prob : ∀ i, μ.mass i = 1/(Fintype.card Λ:ℝ))
    (D : Λ → Prop) (half : 1/2 ≤ μ.pr D) :
    ∃ ν : Law {i // D i}, (∀ i, ν.mass i = 1/(Fintype.card {i // D i}:ℝ)) ∧
      log (Fintype.card Λ:ℝ) ≤ log (Fintype.card {i // D i}:ℝ) + 1 ∧
      ∀ P : Λ → Prop, ν.pr (fun i => P i.val) ≤ 2*μ.pr P := by
  have : Nonempty Λ := μ.support_nonempty.to_subtype.map Subtype.val
  have p : (0:ℝ) < Fintype.card Λ := Nat.cast_pos.mpr Fintype.card_pos
  rw [uniform_pr μ prob,le_div_iff₀ p] at half
  let R := {i // D i}
  have hi : (Fintype.card Λ:ℝ) ≤ 2*Fintype.card R := by linarith only [half]
  have rp : (0:ℝ) < Fintype.card R := by linarith only [hi,p]
  have : Nonempty R := Fintype.card_pos_iff.mp (Nat.cast_pos.mp rp)
  refine ⟨unif R,mass_unif,?_,?_⟩

  · apply (log_le_log p hi).trans
    rw [log_mul (by norm_num) rp.ne',add_comm]
    exact add_le_add le_rfl (by linarith only [log_two_lt_d9])
  intro P
  rw [uniform_pr μ prob,uniform_pr _ mass_unif,← mul_div_assoc,div_le_div_iff₀ rp p]
  have count : Fintype.card {i : R // P i.val} ≤ Fintype.card {i // P i} :=
    Fintype.card_le_of_injective
      (fun i => (⟨i.val.val,i.property⟩ : {i // P i}))
      (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (Subtype.val (p:=P)) e)))
  apply (mul_le_mul (Nat.cast_le.mpr count) hi p.le (Nat.cast_nonneg _)).trans
  exact le_of_eq (by ring)

end BabaiDiameter.LogLog.Orders
