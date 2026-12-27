import BabaiDiameter.Sections.Perfect
import BabaiDiameter.Sections.Quotient
import BabaiDiameter.Primitive.Permutations

/-! Counting quotient coordinates seen by a group action. -/
set_option autoImplicit false
namespace BabaiDiameter.Sharing
open Subgroup Sections Real
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H] {T : ι → Type*} [∀ i, Group (T i)]
  {δ : G →* (∀ i, T i)} {A B D : Subgroup G} {i : ι} {S : Set ι}

def live (δ : G →* (∀ i, T i)) (A : Subgroup G) : Set ι :=
  support δ.range \ support (A.map δ)

theorem in_support : i ∈ support (A.map δ) ↔ ∃ x ∈ A, δ x i ≠ 1 := by
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,n⟩
    exact ⟨x,hx,n⟩
  · rintro ⟨x,hx,n⟩
    exact ⟨_,⟨x,hx,rfl⟩,n⟩

theorem live_iff : i ∈ live δ A ↔ (∃ x, δ x i ≠ 1) ∧ ∀ x ∈ A, δ x i = 1 := by
  have e : i ∈ support δ.range ↔ ∃ x, δ x i ≠ 1 := by
    rw [← Subgroup.map_top,in_support]
    simp
  rw [live,Set.mem_sdiff,e,in_support]
  simp

theorem live_top (δ : G →* (∀ i, T i)) : live δ ⊤ = ∅ := by
  rw [live,Subgroup.map_top,sdiff_self]
  rfl

theorem live_id (δ : G →* (∀ i, T i)) (W : Subgroup G) : (δ.comp W.subtype).range = W.map δ := by
  rw [MonoidHom.range_comp,Subgroup.range_subtype]

end BabaiDiameter.Sharing
