import BabaiDiameter.Eigen.Signature
import BabaiDiameter.Eigen.Values
import BabaiDiameter.Eigen.Schur

/-! Orbit and dimension bound for a common eigenspace. -/
set_option autoImplicit false
namespace BabaiDiameter.Eigen
open Module Submodule OrbitSize Natural
variable {I G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]

variable [Finite G] [FiniteDimensional K V] {D : Subgroup G} [D.Normal]
  (χ : D → K) (ρ : G →* (V ≃ₗ[K] V))

theorem index_degree :
    (inertia χ).index * finrank K (space χ ρ) ≤ finrank K V := by
  let : Fintype (G ⧸ inertia χ) := Fintype.ofFinite _
  let U := fun q : G ⧸ inertia χ => Mixing.act ρ (Quotient.out q) (space χ ρ)
  have sep : Separates U := by
    apply values (fun d : D => endHom ρ d) _ (signature_injective χ)
    rintro i d _ ⟨v,hv,rfl⟩
    exact transport χ ρ _ hv d
  have dim (q) : finrank K (U q) = finrank K (space χ ρ) :=
    LinearEquiv.finrank_map_eq _ _
  rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card]
  exact bound sep dim

omit [Finite G] [FiniteDimensional K V] in
theorem proper (irr : Irreducible ρ) (ne : space χ ρ ≠ ⊥) {d : D}
    (ns : ¬ Scalar ρ (d:G)) : inertia χ ≠ ⊤ := by
  intro he
  have inv : Invariant ρ (space χ ρ) := by
    apply invariant_of
    intro g x hx
    have a : g ∈ inertia χ := he.symm ▸ Subgroup.mem_top _
    exact (space_stable χ ρ).mem ⟨g,a⟩ hx
  have top := (Restriction.stable irr fun g => (inv g).le).resolve_left ne
  apply ns
  refine ⟨χ d,fun v => ?_⟩
  have h : v ∈ space χ ρ := top.symm ▸ Submodule.mem_top
  exact h d

end BabaiDiameter.Eigen
