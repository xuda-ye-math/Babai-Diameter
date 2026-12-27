import BabaiDiameter.Columns.Order

/-! Restriction to fewer tests and the order comparison for column groups. -/
set_option autoImplicit false
namespace BabaiDiameter.Columns
open Phases Blocks Subgroup
open scoped commutatorElement
variable {I J G H : Type*} [Group G] [Group H] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {x y z : G} {T R : Set G} {m n k : ℕ} {j : J}
variable [DecidableEq J]

def readAt (χ : J → G → ℂˣ) (j : J) (f : T → R) : colGroup χ j R →* (T → ℂˣ) where
  toFun v := v.val ∘ f
  map_one' := rfl
  map_mul' _ _ := rfl

def restrictTo (χ : J → G → ℂˣ) (j : J) (inc : T ⊆ R) :=
  readAt χ j (Set.inclusion inc)

omit [DecidableEq J] in
theorem restrict_range (χ : J → G → ℂˣ) (j : J) (inc : T ⊆ R) :
    colGroup χ j T ≤ (restrictTo χ j inc).range := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨x,c,rfl⟩
  exact MonoidHom.mem_range.mpr ⟨⟨_,column_mem χ j (inc c)⟩,rfl⟩

omit [DecidableEq J] in
theorem restrict_order (χ : J → G → ℂˣ) (j : J) (inc : T ⊆ R)
    [Finite (colGroup χ j R)] :
    Nat.card (colGroup χ j T) ≤ Nat.card (colGroup χ j R) := by
  let f := restrictTo χ j inc
  have : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  exact (Subgroup.card_le_of_le (restrict_range χ j inc)).trans
    (Nat.card_le_card_of_surjective _ f.rangeRestrict_surjective)

omit [DecidableEq J] in
theorem restrict_equiv (inc : T ⊆ R) [Finite (colGroup χ j R)]
    (le : Nat.card (colGroup χ j R) ≤ Nat.card (colGroup χ j T)) :
    ∃ E : colGroup χ j R ≃* colGroup χ j T, ∀ v, (E v).val = restrictTo χ j inc v := by
  let f := restrictTo χ j inc
  have : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have r : colGroup χ j T = f.range := Subgroup.eq_of_le_of_card_ge (restrict_range χ j inc)
    ((Nat.card_le_card_of_surjective _ f.rangeRestrict_surjective).trans le)
  let g := f.codRestrict (colGroup χ j T) fun v => (show f v ∈ colGroup χ j T by rw [r]; exact MonoidHom.mem_range.mpr ⟨v,rfl⟩)
  have sur : Function.Surjective g := by
    intro a
    obtain ⟨x,hx⟩ := MonoidHom.mem_range.mp (show a.val ∈ f.range from r ▸ a.property)
    exact ⟨x,Subtype.ext hx⟩
  have eq := le_antisymm le (restrict_order χ j inc)
  exact ⟨MulEquiv.ofBijective g ((Nat.bijective_iff_surjective_and_card g).mpr ⟨sur,eq⟩),fun _ => rfl⟩

end BabaiDiameter.Columns
