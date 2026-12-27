import BabaiDiameter.Sections.Normal

/-! Perfectness of each coordinate subgroup, with empty products allowed. -/
set_option autoImplicit false
namespace BabaiDiameter.Sections
open Subgroup Real
open scoped commutatorElement
variable {G H I : Type*} [Group G] [Group H]
variable {T : I → Type*} [∀ i, Group (T i)] {J K : Set I}

variable [Finite I] [∀ i, IsSimpleGroup (T i)] (na : ∀ i, ¬ IsMulCommutative (T i))
include na

theorem block_perfect (J : Set I) : Group.IsPerfect (block T J) := by
  classical
  rw [Subgroup.isPerfect_iff]
  apply le_antisymm (Subgroup.commutator_le_self _)
  apply block_le
  intro i hi x
  let f := MonoidHom.mulSingle T i
  have sub : (⊤ : Subgroup (T i)).map f ≤ block T J := by
    rintro _ ⟨y,_,rfl⟩
    exact inject_mem hi y
  have := perfect (na i)
  apply commutator_mono sub sub
  rw [← Subgroup.map_commutator,← _root_.commutator_def,Group.IsPerfect.commutator_eq_top]
  exact ⟨x,Subgroup.mem_top _,rfl⟩

theorem normal_perfect (N : Subgroup (∀ i, T i)) [N.Normal] :
    Group.IsPerfect N := by
  rw [normal (N:=N) na]
  exact block_perfect na _

theorem product_perfect : Group.IsPerfect (∀ i, T i) :=
  Group.IsPerfect.top_iff.mp (normal_perfect na ⊤)

end BabaiDiameter.Sections
