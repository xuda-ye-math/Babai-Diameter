import BabaiDiameter.Detection.Split

/-! Restriction of the original quotient to the undetected coordinates. -/
set_option autoImplicit false
namespace BabaiDiameter.Detection
open Subgroup Blocks Phases Vtlean.NonVN
open Real (log log_le_log log_le_sub_one_of_pos)
open scoped commutatorElement
variable {G P L : Type*} [Group G] [Group P] [Group L]
  {V : BallSystem G} {s X Y k : ℝ} {S : Finset G} {q : G →* P} {ψ : G → L}

attribute [local irreducible] Length.stretch

open Sections
variable {ι : Type*} {T : ι → Type*} [∀ i, Group (T i)]
  {f : G →* (∀ i, T i)} {A : Set ι} {B : Set A}

abbrev above (f : G →* (∀ i, T i)) (A : Set ι) := (block T A).comap f

noncomputable def projectTo (f : G →* (∀ i, T i)) (A : Set ι) : above f A →* (∀ i : A, T i) :=
  (identify T A).symm.toMonoidHom.comp (f.subgroupComap (block T A))

theorem project_eq (x : above f A) : extend A (projectTo f A x) = f x :=
  congrArg (block T A).subtype ((identify T A).apply_symm_apply (f.subgroupComap (block T A) x))

theorem project_soluble [Group.IsSolvable f.ker] :
    Group.IsSolvable (projectTo f A).ker := by
  apply soluble (q:=f)
  intro x hx
  rw [← project_eq x,hx,map_one]

theorem hidden (ok : G → Prop) (a : ∀ z ∈ block T A, ∃ x, ok x ∧ f x = z) [Finite G] :
    ∃ R : Finset (above f A), (∀ z, ∃ x ∈ R, projectTo f A x = z) ∧ ∀ x ∈ R, ok x.val := by
  classical
  let R := (Set.toFinite {x : above f A | ok x.val}).toFinset
  have mem (x : above f A) : x ∈ R ↔ ok x.val := Set.Finite.mem_toFinset _
  refine ⟨R,fun z => ?_,fun x => (mem x).mp⟩
  obtain ⟨x,hx,e⟩ := a (extend A z) (identify T A z).2
  have m : x ∈ above f A := Subgroup.mem_comap.mpr (e.symm ▸ (identify T A z).2)
  exact ⟨⟨x,m⟩,(mem _).mpr hx,extend_injective ((project_eq _).trans e)⟩

def nested (B : Set A) : Set ι := Subtype.val '' B

theorem nested_card (B : Set A) : Nat.card (nested B) = Nat.card B :=
  Nat.card_congr (Equiv.Set.image _ _ Subtype.val_injective).symm

theorem nested_member {z : ∀ i : A, T i} (hz : extend A z ∈ block T (nested B)) :
    z ∈ block (fun i : A => T i) B := by
  apply mem_block.mpr
  intro i hi
  rw [← extend_inside z i.2]
  apply mem_block.mp hz
  rintro ⟨j,hj,e⟩
  exact hi ((Subtype.ext e : j = i) ▸ hj)

end BabaiDiameter.Detection
