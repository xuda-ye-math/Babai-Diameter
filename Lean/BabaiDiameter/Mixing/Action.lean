import BabaiDiameter.Restriction.Maximum
import BabaiDiameter.Walk.Convolution

/-! Linear transport of subspaces and real-valued dimension. -/
set_option autoImplicit false
namespace BabaiDiameter.Mixing
open Module Submodule Vtlean.NonVN
variable {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

def act (ρ : H →* (V ≃ₗ[K] V)) (g : H) (U : Submodule K V) :=
  U.map (ρ g).toLinearMap

variable (ρ : H →* (V ≃ₗ[K] V)) (g h : H) (U W : Submodule K V)

@[simp] theorem act_top : act ρ g ⊤ = ⊤ := by
  rw [act,Submodule.map_top,LinearMap.range_eq_top.mpr (ρ g).surjective]

end BabaiDiameter.Mixing
