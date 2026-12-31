import BabaiDiameter.LogLog.PackingHitPair

/-! The probability of hitting a light trajectory has small variance. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Hit
open scoped Classical

variable {I X : Type} {θ α d : ℝ}

def sparse (ρ : Law X) (F : X → Prop) (t : X → Triple I) (α : ℝ) : Prop :=
  (∀ i, ρ.pr (fun x => F x ∧ (t x).1 = i) ≤ α) ∧
  (∀ i, ρ.pr (fun x => F x ∧ (t x).2.1 = i) ≤ α) ∧
  (∀ i, ρ.pr (fun x => F x ∧ (t x).2.2 = i) ≤ α)

variable {ρ : Law X} {F : X → Prop} {t : X → Triple I}

private theorem collision (sp : sparse ρ F t α) :
    (ρ.prod ρ).pr (fun u => F u.2 ∧ conflict (t u.2) (t u.1)) ≤ 3*α := by
  rw [Law.pr_prod]
  apply Law.ex_le_const
  intro x
  let A := fun y => F y ∧ (t y).1 = (t x).1
  let B := fun y => F y ∧ (t y).2.1 = (t x).2.1
  let C := fun y => F y ∧ (t y).2.2 = (t x).2.2
  calc
    _ ≤ ρ.pr A + ρ.pr (fun y => B y ∨ C y) := by
      apply Law.pr_le_add
      intro y
      unfold A B C conflict
      tauto
    _ ≤ α + (α + α) := add_le_add (sp.1 _) ((Law.pr_le_add ρ (fun _ h => h)).trans
      (add_le_add (sp.2.1 _) (sp.2.2 _)))
    _ = _ := by ring

variable [Fintype I]

private theorem pair_bound (nn : 0 ≤ θ) (le : θ ≤ 1) (u : X × X) :
    (trials I θ).pr (fun S => (F u.1 ∧ accept S (t u.1)) ∧ (F u.2 ∧ accept S (t u.2))) ≤
    (θ^3)^2 * (if F u.1 ∧ F u.2 then 1 else 0) +
      (if F u.2 ∧ conflict (t u.2) (t u.1) then 1 else 0) := by
  by_cases h : F u.1 ∧ F u.2
  · simp only [h.1,h.2,true_and,↓reduceIte,mul_one]
    by_cases c : conflict (t u.2) (t u.1)
    · simp only [c,↓reduceIte]
      exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_left (sq_nonneg _))
    · have c' : ¬ conflict (t u.1) (t u.2) := by
        simpa only [conflict,eq_comm] using c
      simp only [c,↓reduceIte,add_zero]
      exact (joint nn le c').le
  · rw [ite_eq_right h,mul_zero,zero_add]
    have zero : (fun S => (F u.1 ∧ accept S (t u.1)) ∧ (F u.2 ∧ accept S (t u.2))) =
        fun _ : Sets I => False := by ext; tauto
    rw [zero,Law.pr_false]
    split <;> norm_num

theorem variance (nn : 0 ≤ θ) (le : θ ≤ 1) (sp : sparse ρ F t α) :
    (trials I θ).ex (fun S => (ρ.pr (fun x => F x ∧ accept S (t x)))^2) ≤
    ((trials I θ).ex (fun S => ρ.pr (fun x => F x ∧ accept S (t x))))^2 + 3*α := by
  let H (S : Sets I) (x : X) := F x ∧ accept S (t x)
  let E (S : Sets I) (u : X × X) := H S u.1 ∧ H S u.2
  have square (S : Sets I) : (ρ.pr (H S))^2 = (ρ.prod ρ).pr (E S) := by
    rw [sq]; exact (Law.pr_prod_and _ _ _ _).symm
  rw [first_moment nn le]
  calc
    _ = (trials I θ).ex (fun S => (ρ.prod ρ).pr (E S)) := Law.ex_congr _ square
    _ = (ρ.prod ρ).ex (fun u => (trials I θ).pr (fun S => E S u)) := swap _ _ E
    _ ≤ (ρ.prod ρ).ex (fun u => (θ^3)^2 * (if F u.1 ∧ F u.2 then 1 else 0) +
          (if F u.2 ∧ conflict (t u.2) (t u.1) then 1 else 0)) :=
      Law.ex_mono _ (pair_bound nn le)
    _ = (θ^3)^2 * ((ρ.prod ρ).pr (fun u => F u.1 ∧ F u.2)) +
        (ρ.prod ρ).pr (fun u => F u.2 ∧ conflict (t u.2) (t u.1)) := by
      rw [Law.ex_add,Law.ex_const_mul,Law.pr_eq,Law.pr_eq]
    _ ≤ _ := by
      rw [Law.pr_prod_and _ _ F F,← sq,← mul_pow]
      exact add_le_add le_rfl (collision sp)

end BabaiDiameter.LogLog.Packing.Hit
