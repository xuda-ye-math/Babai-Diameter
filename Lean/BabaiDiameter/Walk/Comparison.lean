import BabaiDiameter.Walk.Center

/-! Lower comparison for the translated walk energy, on the full intermediate ball. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real Vtlean.NonVN

theorem lower_on_event {α : Type*} (μ : Law α) {f : α → ℝ} {C : ℝ}
    (E : α → Prop) (hf : ∀ x, 0 ≤ f x) (low : ∀ x, E x → C ≤ f x) :
    (1 - μ.pr (fun x => ¬ E x)) * C ≤ μ.ex f := by
  have up := ex_exception μ (f:=fun x => C - f x) (C:=0) (M:=C)
    (fun x => ¬ E x) le_rfl (fun x hx => sub_nonpos.mpr (low _ (not_not.mp hx)))
    (fun x => sub_le_self _ (hf _))
  rw [Law.ex_sub,Law.ex_const] at up
  linarith only [up]

namespace FailedWindow
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v z : G → ℝ} {r i j m : ℕ}
  (h : FailedWindow k X S v R A r)

theorem short_smooth :
    h.smoothLaw.pr (fun g => g ∉ ball A (pathBudget k X)) ≤ selectionError k := by
  have u := geometric_tail h.critical.regime.walkScale_large h.alphabet_nonempty (pathBudget k X)
  rw [pathBudget,neg_div,mul_div_cancel_left₀ _ h.critical.regime.walkScale_pos.ne'] at u
  exact u.trans h.critical.regime.excluded_mass

namespace Selected
variable {h} (s : h.Selected i j m)

noncomputable def objective (z : G → ℝ) := stepEnergy s.stepLaw (v+z)
noncomputable def auxSum (z : G → ℝ) :=
  stepEnergy s.components.first (v+z) + stepEnergy s.components.second (v+z) +
    stepEnergy s.components.third (v+z) + stepEnergy s.components.fourth (v+z)

theorem objective_eq (z : G → ℝ) :
    stepWeight k X m * s.objective z =
      stepEnergy s.components.main (v+z) + weight m * stepEnergy s.components.other (v+z) +
        minorWeight k X * s.auxSum z := s.step_ex _

theorem auxSum_nonneg (z : G → ℝ) : 0 ≤ s.auxSum z :=
  add_nonneg (add_nonneg (add_nonneg (stepEnergy_nonneg _ _) (stepEnergy_nonneg _ _))
    (stepEnergy_nonneg _ _)) (stepEnergy_nonneg _ _)

theorem shifted_pair (z : G → ℝ) :
    stepEnergy s.components.main (v+z) + weight m * stepEnergy s.components.other (v+z) =
      h.smoothLaw.ex (fun d =>
        s.plusLaw.ex (quadratic v (h.witness (i+1)) (shiftCenter v z d)) +
        weight m * s.minusLaw.ex (quadratic v (h.witness i) (shiftCenter v z d))) := by
  simp only [components,stepEnergy_orbit,principal,secondary,ex_convolve,quadratic_shift,
    Law.ex_add,Law.ex_const_mul]

variable [IsSimpleGroup G]
include s

theorem pair_positive : 0 < h.pair i j m :=
  h.pair_pos s.depth (s.cap.le.trans (Nat.le_succ _))

theorem next_positive : 0 < h.pair i (j+1) m :=
  h.pair_pos s.depth (Nat.succ_le_succ s.cap.le)

theorem lower (hz : z ∈ centers v (middleRadius X j)) :
    (1-selectionError k) * h.pair i j m ≤ stepWeight k X m * s.objective z := by
  rw [s.objective_eq,s.shifted_pair]
  apply le_add_of_le_of_nonneg _ (mul_nonneg (minorWeight_pos _ _).le (s.auxSum_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left h.short_smooth 1) s.pair_positive.le)
  exact lower_on_event _ (fun d => d ∈ ball A (pathBudget k X))
    (fun d => add_nonneg (Law.ex_nonneg _ _ fun _ => sq_nonneg _)
      (mul_nonneg (weight_pos _).le (Law.ex_nonneg _ _ fun _ => sq_nonneg _)))
    (fun d hd => s.saddle (h.shifted_mem hz hd))

end Selected
end FailedWindow
end BabaiDiameter
