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

end BabaiDiameter
