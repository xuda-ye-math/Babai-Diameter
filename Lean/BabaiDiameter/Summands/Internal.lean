import BabaiDiameter.Summands.Additivity

/-! The individual perfect components are normal within the short cover. -/
set_option autoImplicit false
namespace BabaiDiameter.Summands
open Subgroup Module
open scoped commutatorElement
variable {G V ι : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {A : Subgroup G} {ρ : Representation ℂ G V} {W : Submodule ℂ V}
open Sections
variable {T : ι → Type*} [∀ i, Group (T i)] {q : G →* (∀ i, T i)}
  {D : Subgroup G} {S : Set ι} {F : BallSystem G} {r : ℝ}

def internal (q : G →* (∀ i, T i)) (D : Subgroup G) (i : ι) : Subgroup D :=
  let A := (factor T i).comap (q.comp D.subtype)
  ⁅A,A⁆

instance normal (i : ι) : (internal q D i).Normal := by
  unfold internal
  infer_instance

theorem original (i : ι) :
    (internal q D i).map D.subtype = component q D (factor T i) := by
  unfold internal component Sections.above
  dsimp only
  rw [Subgroup.map_commutator,← Subgroup.comap_comap,
    Subgroup.map_comap_eq,Subgroup.range_subtype]

variable (h : Cover F q (block T S) r D)
include h

theorem commute {i j : ι} (ne : i ≠ j) : ⁅internal q D i,internal q D j⁆ = ⊥ := by
  apply Subgroup.map_injective D.subtype_injective
  rw [Subgroup.map_commutator,Subgroup.map_bot,original,original]
  exact h.central.commute (coordinate_commute ne)

variable [Finite ι] [∀ i, IsSimpleGroup (T i)] (na : ∀ i, ¬ IsMulCommutative (T i))
include na

theorem above_factor {i : ι} (hi : i ∈ S) :
    Cover F q (factor T i) r ((internal q D i).map D.subtype) := by
  have := block_perfect na ({i} : Set ι)
  rw [original]
  exact h.factor (Sections.mono (Set.singleton_subset_iff.mpr hi))

theorem perfect {i : ι} (hi : i ∈ S) : Group.IsPerfect (internal q D i) := by
  have := (above_factor h na hi).perfect
  rw [Subgroup.isPerfect_iff]
  apply Subgroup.map_injective D.subtype_injective
  rw [Subgroup.map_commutator,commutator_eq_self]

theorem exists_ne_one {i : ι} (hi : i ∈ S) : ∃ x ∈ internal q D i, x ≠ 1 := by
  classical
  obtain ⟨y,n⟩ := exists_ne (1:T i)
  have m := (above_factor h na hi).image
  have t : Pi.mulSingle i y ∈ ((internal q D i).map D.subtype).map q :=
    m.symm ▸ inject_mem (Set.mem_singleton i) y
  obtain ⟨_,⟨x,hx,rfl⟩,e⟩ := t
  refine ⟨x,hx,fun z => n ?_⟩
  rw [z,map_one,map_one] at e
  simpa only [Pi.mulSingle_eq_same,Pi.one_apply] using congrFun e.symm i

end BabaiDiameter.Summands
