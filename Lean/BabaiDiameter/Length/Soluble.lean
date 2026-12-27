import BabaiDiameter.Characters.Chief

/-! An absolute logarithmic bound for the derived length of finite soluble groups. -/
set_option autoImplicit false
namespace BabaiDiameter.Length
open Real Layers Subgroup
variable {G : Type*} [Group G]

theorem finite_order (n : ℕ) (A : Type) [Group A] [Finite A] [Group.IsSolvable A]
    (order : Nat.card A = n) : Subgroup.derivedSeries A (total (log (Nat.card A))) = ⊥ := by
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    apply Characters.step
    intro B g f s lt
    apply ih (Nat.card B) _ B rfl
    rw [← order]
    by_contra! ge
    exact lt.not_ge (log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr ge))

theorem soluble [Finite G] [Group.IsSolvable G] :
    Subgroup.derivedSeries G (total (log (Nat.card G))) = ⊥ := by
  apply Characters.step
  intro A g f s _
  exact finite_order _ _ rfl

theorem total_mono {x y : ℝ} (nn : 0 ≤ x) (le : x ≤ y) : total x ≤ total y :=
  Nat.floor_mono (mul_le_mul_of_nonneg_left (add_le_add_right
    (log_le_log (by linarith) (by linarith)) _) (by norm_num))

theorem end_at [Finite G] [Group.IsSolvable G] {X : ℝ} (le : log (Nat.card G) ≤ X) :
    Subgroup.derivedSeries G (total X) = ⊥ :=
  later soluble (total_mono (card_log G) le)

theorem end_subgroup [Finite G] {X : ℝ} (le : log (Nat.card G) ≤ X)
    (H : Subgroup G) [Group.IsSolvable H] : Layers.term H (total X) = ⊥ := by
  have sub := log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr H.card_le_card_group)
  rw [← Layers.inside,end_at (sub.trans le),Subgroup.map_bot]

end BabaiDiameter.Length
