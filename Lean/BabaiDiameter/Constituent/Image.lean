import BabaiDiameter.LowDegree.Faithful
import BabaiDiameter.Linear.Cover

/-! Passing a central quotient to the image of a linear action. -/
set_option autoImplicit false
namespace BabaiDiameter.Constituent
open Module Submodule OrbitSize Natural
variable {H K V G : Type} [Group H] [Field K] [AddCommGroup V] [Module K V] [Group G]
  {π : H →* G} {ρ : H →* (V ≃ₗ[K] V)}

theorem factor {D : Type} [Group D] {σ : H →* D}
    (onto : Function.Surjective π) (central : π.ker ≤ Subgroup.center H)
    (ker : σ.ker ≤ π.ker) :
    ∃ p : σ.range →* G, (∀ x, p (σ.rangeRestrict x) = π x) ∧
      Function.Surjective p ∧ p.ker ≤ Subgroup.center σ.range := by
  have k : σ.rangeRestrict.ker ≤ π.ker := by rwa [MonoidHom.ker_rangeRestrict]
  let p := σ.rangeRestrict.liftOfSurjective σ.rangeRestrict_surjective ⟨π,k⟩
  have eq : ∀ x, p (σ.rangeRestrict x) = π x :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨π,k⟩
  refine ⟨p,eq,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := onto y
    exact ⟨_,eq x⟩
  intro a
  obtain ⟨x,rfl⟩ := σ.rangeRestrict_surjective a
  intro hx
  have h := central (MonoidHom.mem_ker.mpr ((eq x).symm.trans (MonoidHom.mem_ker.mp hx)))
  apply Subgroup.mem_center_iff.mpr
  intro b
  obtain ⟨y,rfl⟩ := σ.rangeRestrict_surjective b
  rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp h y]

theorem irreducible_range (irr : Irreducible ρ) :
    Irreducible ρ.range.subtype := by
  intro v nv
  apply top_unique
  rw [← irr v nv]
  apply span_mono
  rintro _ ⟨x,rfl⟩
  exact ⟨ρ.rangeRestrict x,rfl⟩

end BabaiDiameter.Constituent
