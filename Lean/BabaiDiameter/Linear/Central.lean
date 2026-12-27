import BabaiDiameter.Linear.Weight

/-! Detecting actual commutation upstairs from commutation modulo the center. -/
set_option autoImplicit false
namespace BabaiDiameter.Natural
open Module OrbitSize
open scoped commutatorElement
variable {H K V G : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]
  [Group G] {ρ : H →* (V ≃ₗ[K] V)} {p : H →* G} {x y : H}

theorem trivial_central (irr : Irreducible ρ) (cen : x ∈ Subgroup.center H)
    (low : weight ρ x < finrank K V) : ρ x = 1 := by
  obtain ⟨v,nv,hv⟩ := fixed ρ low
  apply LinearEquiv.toLinearMap_injective
  refine LinearMap.ext_on (irr v nv) ?_
  rintro _ ⟨g,rfl⟩
  change ρ x (ρ g v) = ρ g v
  rw [← mul_apply_eq_comp,← map_mul,← Subgroup.mem_center_iff.mp cen g,
    map_mul,mul_apply_eq_comp,hv]

variable [FiniteDimensional K V]
theorem commute_lifts (irr : Irreducible ρ) (cen : p.ker ≤ Subgroup.center H)
    (low : 2*weight ρ y < finrank K V) (eq : ⁅p x,p y⁆ = 1) :
    ρ x * ρ y = ρ y * ρ x := by
  have cc : ⁅x,y⁆ ∈ Subgroup.center H := by
    apply cen
    rw [MonoidHom.mem_ker,map_commutatorElement]
    exact eq
  have he := trivial_central irr cc ((weight_comm ρ x y).trans_lt low)
  rwa [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm] at he

omit [FiniteDimensional K V] in
theorem commuted_mem (he : ρ x * ρ y = ρ y * ρ x) {v : V}
    (hv : v ∈ moved ρ y) : delta ρ x v ∈ moved ρ y := by
  obtain ⟨w,rfl⟩ := hv
  refine ⟨delta ρ x w,?_⟩
  simp only [delta_apply,map_sub]
  rw [← mul_apply_eq_comp,← he,mul_apply_eq_comp]
  abel

end BabaiDiameter.Natural
