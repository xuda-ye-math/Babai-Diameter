import BabaiDiameter.Eigen.Index
import BabaiDiameter.Primitive.Subgroup

/-! Reduction at an abelian normal subgroup acting by some nonscalar element. -/
set_option autoImplicit false
namespace BabaiDiameter.Eigen
open Module Submodule OrbitSize Natural
variable {I G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]

variable {ρ : G →* (V ≃ₗ[K] V)} (irr : Irreducible ρ)
include irr

theorem detected {J : Subgroup G} [J.Normal] {x : V} (nx : x ≠ 0)
    (fix : ∀ j ∈ J, ρ j x = x) : J ≤ ρ.ker := by
  intro a ha
  apply MonoidHom.mem_ker.mpr
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext_on (irr x nx)
  rintro _ ⟨g,rfl⟩
  change ρ a (ρ g x) = ρ g x
  have eq := fix _ (Subgroup.Normal.conj_mem' (inferInstance : J.Normal) _ ha g)
  rw [← mul_apply_eq_comp,← map_mul,show a*g = g*(g⁻¹*a*g) by group,map_mul,
    mul_apply_eq_comp,eq]

theorem combine {H : Subgroup G} {U : Submodule K V} (nz : U ≠ ⊥)
    (h : Invariant (ρ.comp H.subtype) U) {i j : ℕ}
    (a : Subgroup.derivedSeries G i ≤ H)
    (b : Subgroup.derivedSeries H j ≤ (onSpace _ h).ker) :
    Subgroup.derivedSeries G (i+j) ≤ ρ.ker := by
  obtain ⟨v,hv,nv⟩ := U.ne_bot_iff.mp nz
  apply detected irr nv
  intro g hg
  rw [← Layers.top,Layers.add,Layers.top] at hg
  have u := Layers.mono a j hg
  rw [← Layers.inside] at u
  obtain ⟨z,hz,rfl⟩ := u
  have e := MonoidHom.mem_ker.mp (b hz)
  change (onSpace _ h z ⟨v,hv⟩ : V) = v
  rw [e]
  rfl

variable [IsAlgClosed K] [FiniteDimensional K V] [Nontrivial V] [Finite G]
theorem reduce {D : Subgroup G} [D.Normal] [IsMulCommutative D]
    (d : D) (ns : ¬ Scalar ρ (d:G)) :
    ∃ H : Subgroup G, 2 ≤ H.index ∧ ∃ U : Submodule K V, U ≠ ⊥ ∧
      H.index * finrank K U ≤ finrank K V ∧
      ∃ h : Invariant (ρ.comp H.subtype) U, Irreducible (onSpace _ h) := by
  obtain ⟨χ,v,nv,eq⟩ := common (ρ.comp D.subtype)
  have ne : space χ ρ ≠ ⊥ := (space χ ρ).ne_bot_iff.mpr ⟨v,eq,nv⟩
  have nt := proper χ ρ irr ne (d:=d) ns
  obtain ⟨U,sub,nz,h,act⟩ := minimal _ ne (space_stable χ ρ)
  refine ⟨_,Primitive.two_index nt,U,nz,?_,h,act⟩
  exact (Nat.mul_le_mul_left _ (Submodule.finrank_mono sub)).trans (index_degree χ ρ)

end BabaiDiameter.Eigen
