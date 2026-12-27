import BabaiDiameter.Constituent.Actions

/-! The rank of a displacement decreases under taking a restriction or a quotient. -/
set_option autoImplicit false
namespace BabaiDiameter.Constituent
open Module Submodule OrbitSize Natural
variable {H K V G : Type} [Group H] [Field K] [AddCommGroup V] [Module K V] [Group G]
  {π : H →* G} {ρ : H →* (V ≃ₗ[K] V)}

namespace Stable
variable {U : Submodule K V} (h : Stable ρ U) [FiniteDimensional K V]

theorem sub_weight (x : H) : Natural.weight h.sub x ≤ Natural.weight ρ x := by
  have le : (Natural.moved h.sub x).map U.subtype ≤ Natural.moved ρ x := by
    rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨v.val,rfl⟩
  have bound := finrank_mono le
  rw [Submodule.finrank_map_subtype_eq] at bound
  exact Nat.cast_le.mpr bound

theorem quot_weight (x : H) : Natural.weight h.quot x ≤ Natural.weight ρ x := by
  have le : Natural.moved h.quot x ≤ (Natural.moved ρ x).map U.mkQ := by
    rintro _ ⟨w,rfl⟩
    obtain ⟨v,rfl⟩ := U.mkQ_surjective w
    refine ⟨Natural.delta ρ x v,⟨v,rfl⟩,?_⟩
    rw [Natural.delta_apply,Natural.delta_apply,h.quot_apply,map_sub]
  exact Nat.cast_le.mpr ((finrank_mono le).trans (Submodule.finrank_map_le _ _))

end Stable

end BabaiDiameter.Constituent
