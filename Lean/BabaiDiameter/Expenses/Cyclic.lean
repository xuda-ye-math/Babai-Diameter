import BabaiDiameter.Detection.Restriction
import BabaiDiameter.Sharing.Product

/-! The logarithmic size of a finite product bounds the number of nontrivial factors. -/
set_option autoImplicit false
namespace BabaiDiameter.Expenses
open Real
variable {ι : Type*} [Finite ι]

theorem number (T : ι → Type*) [∀ i, Group (T i)] [∀ i, Finite (T i)] [∀ i, Nontrivial (T i)] :
    (Nat.card ι:ℝ) ≤ 2 * log (Nat.card (∀ i, T i)) := by
  have i := Sharing.count (Set.univ : Set ι) T
  rw [Set.ncard_univ] at i
  have le : Nat.card (∀ i : (Set.univ : Set ι), T i) ≤ Nat.card (∀ i, T i) :=
    Nat.card_le_card_of_surjective _ Sections.project_onto
  exact i.trans (mul_le_mul_of_nonneg_left
    (log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr le)) (by norm_num))

end BabaiDiameter.Expenses
