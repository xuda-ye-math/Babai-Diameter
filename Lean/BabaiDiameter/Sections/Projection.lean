import BabaiDiameter.Sections.Coordinates

/-! Projection to a subproduct and the complementary kernel. -/
set_option autoImplicit false
namespace BabaiDiameter.Sections
open Subgroup Real
open scoped commutatorElement
variable {G H I : Type*} [Group G] [Group H]
variable {T : I → Type*} [∀ i, Group (T i)] {J K : Set I}

def project (T : I → Type*) [∀ i, Group (T i)] (J : Set I) :
    (∀ i, T i) →* (∀ i : J, T i) where
  toFun x i := x i
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def extend (J : Set I) : (∀ i : J, T i) →* (∀ i, T i) := by
  classical
  exact {
    toFun := fun y i => if h : i ∈ J then y ⟨i,h⟩ else 1
    map_one' := by funext i; by_cases h : i ∈ J <;> simp [h]
    map_mul' := by intros; funext i; by_cases h : i ∈ J <;> simp [h] }

theorem extend_inside (x : ∀ i : J, T i) {i : I} (hi : i ∈ J) :
    extend J x i = x ⟨i,hi⟩ := by
  classical
  simp [extend,hi]

theorem extend_outside (x : ∀ i : J, T i) {i : I} (hi : i ∉ J) :
    extend J x i = 1 := by
  classical
  simp [extend,hi]

theorem project_extend (x : ∀ i : J, T i) : project T J (extend J x) = x :=
  funext fun i => extend_inside x i.property

theorem project_onto : Function.Surjective (project T J) :=
  fun y => ⟨extend J y,project_extend y⟩

theorem kernel : (project T J).ker = block T Jᶜ := by
  classical
  ext x
  rw [MonoidHom.mem_ker,mem_block]
  simp only [Set.mem_compl_iff,not_not]
  exact ⟨fun e i hi => congrFun e ⟨i,hi⟩,fun h => funext fun i => h _ i.property⟩

theorem range : (extend (T:=T) J).range = block T J := by
  classical
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact mem_block.mpr fun _ hi => extend_outside y hi
  · intro h
    refine ⟨project T J x,?_⟩
    funext i
    by_cases hi : i ∈ J
    · exact extend_inside _ hi
    · exact (extend_outside _ hi).trans (mem_block.mp h i hi).symm

end BabaiDiameter.Sections
