import BabaiDiameter.Restriction.Maximum
import BabaiDiameter.Walk.Convolution

/-! Linear transport of subspaces and real-valued dimension. -/
set_option autoImplicit false
namespace BabaiDiameter.Mixing
open Module Submodule Vtlean.NonVN
variable {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

noncomputable def dim (U : Submodule K V) : ℝ := finrank K U

def act (ρ : H →* (V ≃ₗ[K] V)) (g : H) (U : Submodule K V) :=
  U.map (ρ g).toLinearMap

variable (ρ : H →* (V ≃ₗ[K] V)) (g h : H) (U W : Submodule K V)

@[simp] theorem dim_act : dim (act ρ g U) = dim U := by
  rw [dim,act,LinearEquiv.finrank_map_eq,dim]

@[simp] theorem act_one : act ρ 1 U = U := by
  rw [act,map_one]
  exact U.map_id

theorem act_mul : act ρ (g*h) U = act ρ g (act ρ h U) := by
  rw [act,map_mul]
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨ρ h v,⟨v,hv,rfl⟩,rfl⟩
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v,hv,rfl⟩

@[simp] theorem act_sup : act ρ g (U ⊔ W) = act ρ g U ⊔ act ρ g W :=
  map_sup U W _

@[simp] theorem act_inf : act ρ g (U ⊓ W) = act ρ g U ⊓ act ρ g W :=
  map_inf _ (ρ g).injective

@[simp] theorem act_top : act ρ g ⊤ = ⊤ := by
  rw [act,Submodule.map_top,LinearMap.range_eq_top.mpr (ρ g).surjective]

@[simp] theorem act_bot : act ρ g ⊥ = ⊥ := by simp [act]

theorem exchange : dim (act ρ g U ⊓ W) = dim (U ⊓ act ρ g⁻¹ W) := by
  rw [← dim_act ρ g (U ⊓ _),act_inf,← act_mul,mul_inv_cancel,act_one]

@[simp] theorem dim_top : dim (⊤ : Submodule K V) = finrank K V := by simp [dim]
@[simp] theorem dim_bot : dim (⊥ : Submodule K V) = 0 := by simp [dim]
theorem dim_nn : 0 ≤ dim U := Nat.cast_nonneg _

variable [FiniteDimensional K V]

theorem dim_le : dim U ≤ finrank K V := Nat.cast_le.mpr U.finrank_le
theorem dim_mono {A B : Submodule K V} (le : A ≤ B) : dim A ≤ dim B :=
  Nat.cast_le.mpr (finrank_mono le)

theorem modular : dim (U ⊔ W) + dim (U ⊓ W) = dim U + dim W := by
  unfold dim
  exact_mod_cast finrank_sup_add_finrank_inf_eq U W

theorem supermodular (T : Submodule K V) :
    dim (T ⊓ U) + dim (T ⊓ W) ≤ dim (T ⊓ (U ⊔ W)) + dim (T ⊓ (U ⊓ W)) := by
  rw [← modular,inf_inf_distrib_left T U W]
  gcongr
  exact dim_mono (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))


end BabaiDiameter.Mixing
