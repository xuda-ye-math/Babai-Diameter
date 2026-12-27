import BabaiDiameter.Observe.Recovery
import BabaiDiameter.Flags.Locality

/-! Controlling the loss from a single twist in the middle position. -/
set_option autoImplicit false
namespace BabaiDiameter.Decay
open Incidence Incidence.Port Mixing Module Submodule Natural Flags Observe Vtlean.NonVN
variable {b : ℕ} {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

variable (ρ : H →* (V ≃ₗ[K] V)) (x : H) (U W : Submodule K V)

theorem twist_le : act ρ x W ≤ W ⊔ moved ρ x := by
  rintro _ ⟨v,hv,rfl⟩
  refine mem_sup.mpr ⟨v,hv,delta ρ x v,⟨v,rfl⟩,?_⟩
  rw [delta_apply]
  exact add_sub_cancel _ _

variable [FiniteDimensional K V]

theorem dim_sup_le : dim (U ⊔ W) ≤ dim U + dim W := by
  linarith only [modular U W,dim_nn (U ⊓ W)]

theorem dim_combine (a : Port → H) (i : Port) : dim (combine ρ a i U W) ≤ dim U + dim W := by
  simpa only [dim_act,combine] using dim_sup_le (act ρ ((a i)⁻¹ * a (left i)) U)
    (act ρ ((a i)⁻¹ * a (right i)) W)

theorem twist :
    dim (moved ρ x ⊓ (U ⊔ act ρ x W)) ≤ dim (moved ρ x ⊓ (U ⊔ W)) + dim (U ⊓ W) := by
  have h := twist_le ρ x⁻¹ (act ρ x W)
  rw [← act_mul,inv_mul_cancel,act_one,moved_inv] at h
  have le : moved ρ x ⊔ (U ⊔ W) ≤ moved ρ x ⊔ (U ⊔ act ρ x W) :=
    sup_le le_sup_left (sup_le (le_sup_left.trans le_sup_right)
      (h.trans (sup_le (le_sup_right.trans le_sup_right) le_sup_left)))
  have a := dim_sup_le U (act ρ x W)
  rw [dim_act] at a
  linarith only [a,dim_mono le,modular U W,modular (moved ρ x) (U ⊔ W),
    modular (moved ρ x) (U ⊔ act ρ x W)]

omit [FiniteDimensional K V] in
theorem preserve : act ρ x (moved ρ x) = moved ρ x := by
  have h := moved_conj ρ x x
  rw [mul_inv_cancel_right] at h
  exact h.symm

omit [FiniteDimensional K V] in
theorem cancel :
    dim (moved ρ x ⊓ act ρ x U) = dim (moved ρ x ⊓ U) := by
  rw [← dim_act ρ x (moved ρ x ⊓ U),act_inf,preserve]

end BabaiDiameter.Decay
