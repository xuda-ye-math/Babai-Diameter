import BabaiDiameter.Amplify.Iterate
import BabaiDiameter.ClassSize.Cover

/-! A failure of the class bound yields a short commutator of small nonzero rank. -/
set_option autoImplicit false
namespace BabaiDiameter.Amplify
open Module Submodule Vtlean.NonVN Natural Mixing
variable {H G K V : Type*} [Group H] [Group G] [Field K] [AddCommGroup V] [Module K V]

open scoped commutatorElement
variable [IsSimpleGroup G] (na : ¬ IsMulCommutative G)
  {B : BallSystem G} (gen : Subgroup.closure (B.sets 1 : Set G) = ⊤)
include na gen

theorem letter {x : G} (nx : x ≠ 1) : ∃ g ∈ B.sets 1, ⁅g,x⁆ ≠ 1 := by
  by_contra! no
  have h : x ∈ Subgroup.centralizer (B.sets 1 : Set G) :=
    Subgroup.mem_centralizer_iff_commutator_eq_one.mpr no
  rw [← Subgroup.centralizer_closure,gen,Subgroup.coe_top,Subgroup.centralizer_univ] at h
  have bot := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G)).resolve_right
    (fun ht => na (Subgroup.center_eq_top_iff.mp ht))
  rw [bot] at h
  exact nx (Subgroup.mem_bot.mp h)

variable [Fintype G] [Fintype K] [FiniteDimensional K V] {p : H →* G}
  {ρ : H →* (V ≃ₗ[K] V)} (a : DenseCover p ρ)
include a

theorem seed {x : G} (hx : x ∈ B.sets 1) (nx : x ≠ 1) (no : ¬ LargeClass x) :
    ∃ y : H, p y ∈ B.sets 4 ∧ 1 ≤ weight ρ y ∧ weight ρ y ≤ finrank K V/2^24 := by
  obtain ⟨g,hg,ng⟩ := letter na gen nx
  obtain ⟨z,rfl⟩ := a.onto x
  obtain ⟨t,rfl⟩ := a.onto g
  refine ⟨⁅t,z⁆,?_,nontrivial ρ ?_,(a.small_comm na no t).le⟩
  · rw [map_commutatorElement]
    exact B.mono (by norm_num : (2:ℝ)*1+2*1 ≤ 4) (B.commutator zero_le_one zero_le_one hg hx)
  · intro eq
    have one := a.injective (eq.trans (map_one ρ).symm)
    rw [← map_commutatorElement,one,map_one] at ng
    exact ng rfl


end BabaiDiameter.Amplify
