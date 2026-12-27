import BabaiDiameter.Eigen.Invariant

/-! Minimal invariant subspaces yield irreducible representations. -/
set_option autoImplicit false
namespace BabaiDiameter.Eigen
open Module Submodule OrbitSize Natural
variable {I G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]

variable [FiniteDimensional K V] (ρ : G →* (V ≃ₗ[K] V)) {E : Submodule K V}

theorem minimal (nz : E ≠ ⊥) (stable : Invariant ρ E) :
    ∃ U : Submodule K V, U ≤ E ∧ U ≠ ⊥ ∧ ∃ h : Invariant ρ U, Irreducible (onSpace ρ h) := by
  classical
  let P := fun n : ℕ => ∃ U : Submodule K V,
    U ≤ E ∧ U ≠ ⊥ ∧ Invariant ρ U ∧ finrank K U = n
  have ex : ∃ n, P n := ⟨_,E,le_rfl,nz,stable,rfl⟩
  obtain ⟨U,sub,ne,h,degree⟩ := Nat.find_spec ex
  refine ⟨U,sub,ne,h,?_⟩
  intro v nv
  have nv' : (v : V) ≠ 0 := fun e => nv (Subtype.ext e)
  let W := span K (Set.range (fun g => ρ g (v : V)))
  have w : W ≤ U := by
    refine span_le.mpr ?_
    rintro _ ⟨g,rfl⟩
    exact h.mem g v.property
  have n : W ≠ ⊥ := by
    apply W.ne_bot_iff.mpr
    refine ⟨v,subset_span ⟨1,?_⟩,nv'⟩
    simp
  have eq : W = U := by
    apply Submodule.eq_of_le_of_finrank_le w
    rw [degree]
    exact Nat.find_min' ex ⟨W,w.trans sub,n,invariant_span _ _,rfl⟩
  apply Submodule.map_injective_of_injective U.subtype_injective
  rw [map_subtype_top,map_span,← Set.range_comp]
  exact eq

end BabaiDiameter.Eigen
