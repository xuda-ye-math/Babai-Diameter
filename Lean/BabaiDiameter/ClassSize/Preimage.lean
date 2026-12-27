import BabaiDiameter.ClassSize.Triple

/-! A large-rank map has small inverse images of small subspaces. -/
set_option autoImplicit false
namespace BabaiDiameter.ClassSize
open Module Submodule Finset OrbitSize
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem preimage_rank (A : V →ₗ[K] V) (U : Submodule K V) :
    finrank K (U.comap A) + finrank K (LinearMap.range A) ≤
      finrank K U + finrank K V := by
  let W := U.comap A
  let D := A.domRestrict W
  have r : finrank K (LinearMap.range D) ≤ finrank K U := by
    apply finrank_mono
    rintro _ ⟨v,rfl⟩
    exact v.property
  let f : LinearMap.ker D →ₗ[K] LinearMap.ker A :=
    { toFun := fun v => ⟨v.val.val,v.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective f := fun _ _ eq => Subtype.ext (Subtype.ext
    (congrArg (fun v : LinearMap.ker A => v.val) eq))
  have k := LinearMap.finrank_le_finrank_of_injective inj
  change finrank K W + _ ≤ _
  have p := D.finrank_range_add_finrank_ker
  have q := A.finrank_range_add_finrank_ker
  omega

variable [Fintype K] [Fintype V]

noncomputable def points (U : Submodule K V) : Finset V := by
  classical exact univ.filter (fun v => v ∈ U)

omit [Fintype K] [FiniteDimensional K V] in
theorem mem_points {U : Submodule K V} {v : V} : v ∈ points U ↔ v ∈ U := by
  classical simp [points]

theorem card_points (U : Submodule K V) :
    (points U).card = Fintype.card K ^ finrank K U := by
  classical
  let e : (points U) ≃ U :=
    { toFun := fun v => ⟨v.val,mem_points.mp v.property⟩
      invFun := fun v => ⟨v.val,mem_points.mpr v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_coe,Fintype.card_congr e,Module.card_fintype (finBasis K U),
    Fintype.card_fin]

end BabaiDiameter.ClassSize
