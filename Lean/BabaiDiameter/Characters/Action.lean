import BabaiDiameter.Characters.Space
import BabaiDiameter.Eigen.Invariant

/-! Contragredient action by precomposition with the inverse automorphism. -/
set_option autoImplicit false
namespace BabaiDiameter.Characters
open Module Submodule
variable {A G K : Type*} [Group A] [Group G] [Field K]

variable (σ : G →* MulAut A)

def act (K : Type*) [Field K] : G →* ((A → K) ≃ₗ[K] (A → K)) where
  toFun g :=
    { toFun := fun f x => f ((σ g)⁻¹ x)
      invFun := fun f x => f (σ g x)
      left_inv := fun f => funext fun x =>
        congrArg f ((σ g).symm_apply_apply x)
      right_inv := fun f => funext fun x =>
        congrArg f ((σ g).apply_symm_apply x)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_mul' g h := by
    apply LinearEquiv.ext
    intro f
    ext x
    change f ((σ (g*h))⁻¹ x) = f ((σ h)⁻¹ ((σ g)⁻¹ x))
    rw [map_mul,mul_inv_rev]
    rfl
  map_one' := by
    apply LinearEquiv.ext
    intro f
    ext x
    change f ((σ 1)⁻¹ x) = f x
    rw [map_one,inv_one]; rfl

theorem act_apply (g : G) (f : A → K) (x : A) :
    act σ K g f x = f ((σ g)⁻¹ x) := rfl

theorem stable : Eigen.Invariant (act σ K) (space A K) := by
  apply Eigen.invariant_of
  intro g f hf x y
  rw [act_apply,act_apply,act_apply,map_mul,hf _ _]

end BabaiDiameter.Characters
