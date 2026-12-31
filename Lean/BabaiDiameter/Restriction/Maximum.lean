import BabaiDiameter.OrbitSize.Collision

/-! An invariant supermodular function attains its maximum at an invariant
subspace. Choose the maximizer of greatest dimension. -/
set_option autoImplicit false
namespace BabaiDiameter.Restriction
open Module Submodule OrbitSize Finset
variable {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]
  {ρ : H →* (V ≃ₗ[K] V)}

theorem stable (irr : Irreducible ρ) {U : Submodule K V}
    (fix : ∀ h, U.map (ρ h).toLinearMap ≤ U) : U = ⊥ ∨ U = ⊤ := by
  by_cases zero : U = ⊥
  · exact Or.inl zero
  obtain ⟨v,hv,nv⟩ := U.ne_bot_iff.mp zero
  right
  apply top_unique
  rw [← irr v nv]
  apply span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact fix g ⟨v,hv,rfl⟩

end BabaiDiameter.Restriction
