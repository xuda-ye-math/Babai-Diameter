import BabaiDiameter.Sections.Coordinates

/-! A normal subgroup of a product of nonabelian simple groups is a coordinate subgroup. -/
set_option autoImplicit false
namespace BabaiDiameter.Sections
open Subgroup Real
open scoped commutatorElement
variable {G H I : Type*} [Group G] [Group H]
variable {T : I → Type*} [∀ i, Group (T i)] {J K : Set I}

variable {N : Subgroup (∀ i, T i)} [N.Normal] [∀ i, IsSimpleGroup (T i)]

theorem coordinate [DecidableEq I] {i : I} (na : ¬ IsMulCommutative (T i))
    {x : ∀ i, T i} (hx : x ∈ N) (ne : x i ≠ 1) (y : T i) : Pi.mulSingle i y ∈ N := by
  let e := MonoidHom.mulSingle T i
  have n : N.comap e ≠ ⊥ := by
    intro zero
    apply ne
    have c : x i ∈ Subgroup.center (T i) := by
      apply Subgroup.mem_center_iff.mpr
      intro a
      apply commutatorElement_eq_one_iff_mul_comm.mp
      have h : e ⁅a,x i⁆ = ⁅e a,x⁆ := by
        funext j
        by_cases k : j = i
        · subst j
          simp [e,commutatorElement_def]
        · simp [e,commutatorElement_def,Pi.mulSingle_eq_of_ne k]
      have m : ⁅a,x i⁆ ∈ N.comap e := by
        rw [Subgroup.mem_comap,h]
        exact commutator_le_right ⊤ N
          (commutator_mem_commutator (Subgroup.mem_top _) hx)
      rw [zero] at m
      exact Subgroup.mem_bot.mp m
    rw [centerless na] at c
    exact Subgroup.mem_bot.mp c
  have top := (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left n
  exact (show y ∈ N.comap e from top.symm ▸ Subgroup.mem_top y)

def support (N : Subgroup (∀ i, T i)) : Set I := {i | ∃ x ∈ N, x i ≠ 1}

theorem normal [Finite I] (na : ∀ i, ¬ IsMulCommutative (T i)) :
    N = block T (support N) := by
  classical
  apply le_antisymm
  · intro x hx
    exact mem_block.mpr fun i h => by_contra fun ne => h ⟨x,hx,ne⟩
  · apply block_le
    rintro i ⟨x,hx,ne⟩ y
    exact coordinate (na i) hx ne y

end BabaiDiameter.Sections
