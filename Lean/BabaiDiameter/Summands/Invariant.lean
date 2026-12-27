import BabaiDiameter.Summands.Scalar

/-! Commuting operators preserve both the kernel and the image of a spectral shift. -/
set_option autoImplicit false
namespace BabaiDiameter.Summands
open Subgroup Module
open scoped commutatorElement
variable {G V ι : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {A : Subgroup G} {ρ : Representation ℂ G V} {W : Submodule ℂ V}

theorem up {K : Submodule ℂ W} (ne : K ≠ ⊥) : K.map W.subtype ≠ ⊥ := by
  have := Submodule.nontrivial_iff_ne_bot.mpr ne
  exact Submodule.nontrivial_iff_ne_bot.mp (W.equivSubtypeMap K).injective.nontrivial

theorem stable_image (s : Stable ρ A W) (f : Module.End ℂ W)
    (comm : ∀ g ∈ A, ∀ x : W, ∀ y : W, y.val = ρ g x.val → (f y).val = ρ g (f x).val) :
    Stable ρ A ((LinearMap.range f).map W.subtype) ∧
    Stable ρ A ((LinearMap.ker f).map W.subtype) := by
  constructor
  · rintro g hg _ ⟨_,⟨x,rfl⟩,rfl⟩
    let y : W := ⟨ρ g x.val,s g hg _ x.2⟩
    exact ⟨f y,⟨y,rfl⟩,comm g hg x y rfl⟩
  · rintro g hg _ ⟨x,hx,rfl⟩
    let y : W := ⟨ρ g x.val,s g hg _ x.2⟩
    refine ⟨y,LinearMap.mem_ker.mpr (Subtype.ext ?_),rfl⟩
    rw [comm g hg x y rfl,LinearMap.mem_ker.mp hx]
    exact map_zero _

end BabaiDiameter.Summands
