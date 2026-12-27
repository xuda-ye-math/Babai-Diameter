import BabaiDiameter.Amplify.Kernels

/-! The fixed space of a product is controlled by two intersections. -/
set_option autoImplicit false
namespace BabaiDiameter.Amplify
open Module Submodule Vtlean.NonVN Natural Mixing
variable {H G K V : Type*} [Group H] [Group G] [Field K] [AddCommGroup V] [Module K V]

variable [FiniteDimensional K V] (ρ : H →* (V ≃ₗ[K] V))

theorem product (x y : H) :
    dim (fixedSpace ρ (x*y)) ≤ dim (moved ρ y ⊓ moved ρ x) +
      dim (fixedSpace ρ y ⊓ fixedSpace ρ x) := by
  let W := fixedSpace ρ (x*y)
  let D := (delta ρ y).domRestrict W
  have r : finrank K (LinearMap.range D) ≤ finrank K (moved ρ y ⊓ moved ρ x : Submodule K V) := by
    apply finrank_mono
    rintro _ ⟨v,rfl⟩
    refine ⟨⟨v.val,rfl⟩,⟨-ρ y v,?_⟩⟩
    change delta ρ x (-ρ y v) = delta ρ y v
    rw [delta_apply,map_neg,← mul_apply_eq_comp,← map_mul,(mem_fixed ρ).mp v.property,delta_apply]
    abel
  let A := fixedSpace ρ y ⊓ fixedSpace ρ x
  have fixed (v : LinearMap.ker D) : v.val.val ∈ A := by
    have hy : v.val.val ∈ fixedSpace ρ y := v.property
    have hx := (mem_fixed ρ).mp v.val.property
    rw [map_mul,mul_apply_eq_comp,(mem_fixed ρ).mp hy] at hx
    exact ⟨hy,(mem_fixed ρ).mpr hx⟩
  let f : LinearMap.ker D →ₗ[K] A :=
    { toFun := fun v => ⟨v.val.val,fixed v⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective f := fun _ _ eq => Subtype.ext (Subtype.ext
    (congrArg (fun v : A => v.val) eq))
  have k := LinearMap.finrank_le_finrank_of_injective inj
  unfold dim
  exact_mod_cast D.finrank_range_add_finrank_ker.symm.le.trans (Nat.add_le_add r k)


end BabaiDiameter.Amplify
