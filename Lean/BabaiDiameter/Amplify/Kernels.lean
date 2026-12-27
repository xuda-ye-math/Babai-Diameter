import BabaiDiameter.Mixing.Walk

/-! Fixed spaces are transported by conjugation and complement the rank. -/
set_option autoImplicit false
namespace BabaiDiameter.Amplify
open Module Submodule Vtlean.NonVN Natural Mixing
variable {H G K V : Type*} [Group H] [Group G] [Field K] [AddCommGroup V] [Module K V]

variable (ρ : H →* (V ≃ₗ[K] V))

def fixedSpace (x : H) := LinearMap.ker (delta ρ x)

theorem mem_fixed {x : H} {v : V} : v ∈ fixedSpace ρ x ↔ ρ x v = v := by
  rw [fixedSpace,LinearMap.mem_ker,delta_apply,sub_eq_zero]

theorem fixed_conj (g x : H) :
    fixedSpace ρ (g*x*g⁻¹) = act ρ g (fixedSpace ρ x) := by
  ext v
  rw [mem_fixed]
  constructor
  · intro eq
    have h := congrArg (ρ g⁻¹) eq
    rw [← mul_apply_eq_comp,← map_mul,show g⁻¹*(g*x*g⁻¹) = x*g⁻¹ by group,
      map_mul,mul_apply_eq_comp] at h
    exact ⟨_,(mem_fixed ρ).mpr h,reverse ρ g v⟩
  · rintro ⟨w,hw,rfl⟩
    change ρ _ (ρ g w) = ρ g w
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel_right,map_mul,mul_apply_eq_comp,
      (mem_fixed ρ).mp hw]

theorem rank_nullity [FiniteDimensional K V] (x : H) :
    weight ρ x + dim (fixedSpace ρ x) = finrank K V := by
  unfold weight moved dim fixedSpace
  exact_mod_cast (delta ρ x).finrank_range_add_finrank_ker

theorem trivial : weight ρ 1 = 0 := by
  have eq : delta ρ 1 = 0 := by ext v; simp [delta_apply]
  have bot : moved ρ 1 = ⊥ := by
    apply bot_unique
    rintro _ ⟨v,rfl⟩
    rw [eq]
    exact zero_mem _
  rw [weight,bot,finrank_bot,Nat.cast_zero]

theorem nontrivial [FiniteDimensional K V] {x : H} (hx : ρ x ≠ 1) :
    1 ≤ weight ρ x := by
  obtain ⟨v,hv⟩ := delta_ne ρ hx
  have nz : moved ρ x ≠ ⊥ := (moved ρ x).ne_bot_iff.mpr ⟨_,⟨v,rfl⟩,hv⟩
  have le := Nat.one_le_iff_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp nz)
  unfold weight
  exact_mod_cast le


end BabaiDiameter.Amplify
