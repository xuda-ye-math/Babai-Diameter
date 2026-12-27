import BabaiDiameter.Length.Layers
import Mathlib.GroupTheory.IsPerfect

/-! Centerlessness and perfectness of nonabelian simple groups. -/
set_option autoImplicit false
namespace BabaiDiameter.Sections
open Subgroup Real
open scoped commutatorElement
variable {G H I : Type*} [Group G] [Group H]

variable [IsSimpleGroup G] (na : ¬ IsMulCommutative G)
include na

theorem centerless : Subgroup.center G = ⊥ :=
  (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_right
    (fun h => na (Subgroup.center_eq_top_iff.mp h))

theorem perfect : Group.IsPerfect G := by
  constructor
  apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left
  intro e
  apply na
  have k : (⊤ : Subgroup G) ≤ centralizer (Set.univ : Set G) := by
    rw [← Subgroup.coe_top,← commutator_eq_bot_iff_le_centralizer]
    exact e
  rw [centralizer_univ] at k
  exact Subgroup.center_eq_top_iff.mp (top_unique k)

omit na in
theorem inj_or_zero (f : G →* H) :
    Function.Injective f ∨ ∀ x, f x = 1 := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker with e | e
  · exact .inl (f.ker_eq_bot_iff.mp e)
  · exact .inr fun x => MonoidHom.mem_ker.mp (e.symm ▸ Subgroup.mem_top x)

end BabaiDiameter.Sections
