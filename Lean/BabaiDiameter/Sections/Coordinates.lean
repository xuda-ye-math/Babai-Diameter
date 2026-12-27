import BabaiDiameter.Sections.Simple

/-! Coordinate subgroups of finite direct products. -/
set_option autoImplicit false
namespace BabaiDiameter.Sections
open Subgroup Real
open scoped commutatorElement
variable {G H I : Type*} [Group G] [Group H]
variable {T : I → Type*} [∀ i, Group (T i)] {J K : Set I}

def block (T : I → Type*) [∀ i, Group (T i)] (J : Set I) :
    Subgroup (∀ i, T i) := Subgroup.pi Jᶜ (fun _ => ⊥)

theorem mem_block {x : ∀ i, T i} : x ∈ block T J ↔ ∀ i, i ∉ J → x i = 1 := by
  simp only [block,Subgroup.mem_pi,Set.mem_compl_iff,Subgroup.mem_bot]

instance normal_block : (block T J).Normal := by
  constructor
  intro x hx y
  apply mem_block.mpr
  intro i hi
  simp [mem_block.mp hx i hi]

theorem mono (le : J ⊆ K) : block T J ≤ block T K := by
  intro x hx
  exact mem_block.mpr fun i hi => mem_block.mp hx _ (fun k => hi (le k))

theorem intersection : block T J ⊓ block T K = block T (J ∩ K) := by
  refine le_antisymm ?_ (le_inf (mono Set.inter_subset_left) (mono Set.inter_subset_right))
  intro x hx
  apply mem_block.mpr
  intro i hi
  by_cases j : i ∈ J
  · exact mem_block.mp hx.2 i (fun k => hi ⟨j,k⟩)
  · exact mem_block.mp hx.1 i j

theorem empty : block T ∅ = ⊥ := by
  apply bot_unique
  intro x hx
  exact Subgroup.mem_bot.mpr (funext fun i => mem_block.mp hx i (Set.notMem_empty _))

theorem all : block T Set.univ = ⊤ :=
  top_unique fun _ _ => mem_block.mpr fun _ hi => (hi (Set.mem_univ _)).elim

variable [DecidableEq I]
theorem inject_mem {i : I} (hi : i ∈ J) (x : T i) : Pi.mulSingle i x ∈ block T J :=
  mem_block.mpr fun j hn => Pi.mulSingle_eq_of_ne (show j ≠ i from fun e => hn (e.symm ▸ hi)) x

theorem block_le [Finite I] {N : Subgroup (∀ i, T i)}
    (h : ∀ i ∈ J, ∀ x : T i, Pi.mulSingle i x ∈ N) : block T J ≤ N := by
  intro x hx
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro i
  by_cases k : i ∈ J
  · exact h i k _
  · rw [mem_block.mp hx i k,Pi.mulSingle_one]
    exact N.one_mem

end BabaiDiameter.Sections
