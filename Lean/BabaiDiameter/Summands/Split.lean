import BabaiDiameter.Summands.Invariant

/-! The eigenspace and shifted range split the dimension while preserving all other actions. -/
set_option autoImplicit false
namespace BabaiDiameter.Summands
open Subgroup Module
open scoped commutatorElement
variable {G V ι : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {A : Subgroup G} {ρ : Representation ℂ G V} {W : Submodule ℂ V}

theorem split [FiniteDimensional ℂ V] [Group.IsPerfect A]
    (ne : W ≠ ⊥) (s : Stable ρ A W) (f : FreeOfFixed ρ A) :
    ∃ U Y : Submodule ℂ V, U ≠ ⊥ ∧ Y ≠ ⊥ ∧
      finrank ℂ U + finrank ℂ Y = finrank ℂ W ∧
      ∀ B : Subgroup G, ⁅B,A⁆ = ⊥ → Stable ρ B W → Stable ρ B U ∧ Stable ρ B Y := by
  obtain ⟨g,hg,ns⟩ := non_scalar ne s f
  let a : Module.End ℂ W := (ρ g).restrict (s g hg)
  have := Submodule.nontrivial_iff_ne_bot.mpr ne
  obtain ⟨z,e⟩ := Module.End.exists_eigenvalue a
  let l := a - z • (1 : Module.End ℂ W)
  have t : LinearMap.ker l ≠ ⊥ := by
    rw [Module.End.hasEigenvalue_iff,Module.End.eigenspace_def] at e
    exact e
  have n : LinearMap.range l ≠ ⊥ := by
    intro h
    have u := sub_eq_zero.mp (LinearMap.range_eq_bot.mp h)
    apply ns
    refine ⟨z,fun w hw => ?_⟩
    exact congrArg W.subtype (DFunLike.congr_fun u (⟨w,hw⟩ : W))
  refine ⟨_,_,up n,up t,?_,?_⟩
  · rw [Submodule.finrank_map_subtype_eq,Submodule.finrank_map_subtype_eq]
    exact LinearMap.finrank_range_add_finrank_ker l
  · intro B cb st
    apply stable_image st
    intro b hb x y hy
    have c : g*b = b*g :=
      mem_centralizer_iff.mp (commutator_eq_bot_iff_le_centralizer.mp cb hb) g hg
    change ρ g y.val - z • y.val = ρ b (ρ g x.val - z • x.val)
    rw [hy,map_sub,map_smul,← mul_apply_eq_comp,← map_mul,c,map_mul,mul_apply_eq_comp]

end BabaiDiameter.Summands
