import BabaiDiameter.Layers.Series

/-! Products of commuting normal subgroups of class at most two. -/
set_option autoImplicit false
namespace BabaiDiameter.Layers
open Subgroup Real
open scoped commutatorElement
variable {G : Type*} [Group G]

def Two (D : Subgroup G) : Prop := ⁅D,D⁆ ≤ centralizer (D : Set G)

theorem two_bot : Two (⊥ : Subgroup G) :=
  (⊥ : Subgroup G).commutator_le_self.trans bot_le

variable {D W : Subgroup G}

theorem Two.extend [D.Normal] [W.Normal] (a : Two D) (b : Two W)
    (comm : W ≤ centralizer (D : Set G)) : Two (D ⊔ W) := by
  have other := le_centralizer_iff.mp comm
  have zero := commutator_eq_bot_iff_le_centralizer.mpr comm
  have zero' := commutator_eq_bot_iff_le_centralizer.mpr other
  have eq : ⁅D ⊔ W,D ⊔ W⁆ = ⁅D,D⁆ ⊔ ⁅W,W⁆ := by
    rw [commutator_sup_right,commutator_sup_left,commutator_sup_left,zero,zero',bot_sup_eq,
      sup_bot_eq]
  unfold Two at *
  rw [eq,le_centralizer_iff]
  exact sup_le (le_centralizer_iff.mp (sup_le a (W.commutator_le_self.trans comm)))
    (le_centralizer_iff.mp (sup_le (D.commutator_le_self.trans other) b))

theorem of_step (comm : W ≤ centralizer (D : Set G)) (step : ⁅W,W⁆ ≤ D) : Two W :=
  step.trans (le_centralizer_iff.mp comm)

theorem backward {l : ℕ} (endAt : term W l ≤ D)
    (back : ∀ i < l, term W (i+1) ≤ D → term W i ≤ D) : W ≤ D := by
  have h (i : ℕ) (le : i ≤ l) : term W (l-i) ≤ D := by
    induction i with
    | zero => exact endAt
    | succ i ih =>
      apply back _ (by omega)
      rw [show l-(i+1)+1 = l-i by omega]
      exact ih (by omega)
  simpa using h l le_rfl


end BabaiDiameter.Layers
