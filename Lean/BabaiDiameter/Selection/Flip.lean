import BabaiDiameter.Blocks.Spectra

/-! Flipping one bit gives a uniform two-way bound on the number of missed tests. -/
set_option autoImplicit false
namespace BabaiDiameter.Selection
open Finset Real
variable {α : Type*} [Fintype α] [DecidableEq α] {Y s : ℝ}

def flipAt (i : α) (A : Finset α) : Finset α :=
  if i ∈ A then A.erase i else insert i A

omit [Fintype α] in
theorem flip_twice (i : α) : Function.Involutive (flipAt i) := by
  intro A
  by_cases e : i ∈ A
  · simp [flipAt,e,insert_erase e]
  · simp [flipAt,e]

def Covers (hit : α → Finset α → Prop) : Prop :=
  ∀ i A, i ∉ A → hit i A ∨ hit i (insert i A)

variable {hit : α → Finset α → Prop}

omit [Fintype α] in
theorem Covers.either (h : Covers hit) (i : α) (A : Finset α) :
    hit i A ∨ hit i (flipAt i A) := by
  unfold flipAt
  split
  · next p =>
    have t := h i _ (notMem_erase i A)
    rw [insert_erase p] at t
    exact t.symm
  · next p => exact h i A p

open scoped Classical in
theorem Covers.average (h : Covers hit) (i : α) :
    2 * (∑ A : Finset α, if ¬ hit i A then 1 else 0 : ℕ) ≤ ∑ _ : Finset α, (1:ℕ) := by
  let f := fun A => if ¬hit i A then 1 else 0
  let e := Function.Involutive.toPerm _ (flip_twice i)
  have r : (∑ A, (f A + f (e A))) ≤ ∑ _ : Finset α, (1:ℕ) := by
    apply sum_le_sum
    intro A _
    change f A + f (flipAt i A) ≤ 1
    unfold f
    rcases h.either i A with t | t <;> simp only [t,not_true_eq_false,ite_false] <;>
      split <;> decide
  rw [sum_add_distrib,Equiv.sum_comp e f,← two_mul] at r
  exact r

end BabaiDiameter.Selection
