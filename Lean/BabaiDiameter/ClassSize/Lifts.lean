import BabaiDiameter.Restriction.Encode
import BabaiDiameter.Linear.Central

/-! The central ambiguity costs the images of two vectors, even without
a scalar description of the center. -/
set_option autoImplicit false
namespace BabaiDiameter.ClassSize
open Module Submodule OrbitSize Restriction Real
open scoped commutatorElement
variable {H K V G : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]
  [Group G] {ρ : H →* (V ≃ₗ[K] V)} {p : H →* G}

def cen {A : Type*} [Group A] (x : A) := Subgroup.centralizer ({x} : Set A)

theorem mem_cen {A : Type*} [Group A] {x y : A} : y ∈ cen x ↔ Commute y x :=
  Subgroup.mem_centralizer_singleton_iff

theorem detect (irr : Irreducible ρ) (inj : Function.Injective ρ)
    (center : p.ker ≤ Subgroup.center H)
    {x h : H} (comm : p h ∈ cen (p x)) {v : V} (nv : v ≠ 0)
    (one : ρ h v = v) (two : ρ h (ρ x v) = ρ x v) : h ∈ cen x := by
  have central : ⁅h,x⁆ ∈ Subgroup.center H := by
    apply center
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_commute]
    exact mem_cen.mp comm
  have eq : ρ ⁅h,x⁆ (ρ x v) = ρ x v := by
    rw [← mul_apply_eq_comp,← map_mul,commutatorElement_def,inv_mul_cancel_right,
      map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp]
    have e := Natural.reverse ρ h v
    rw [show ρ h⁻¹ v = v from (ρ h).injective (e.trans one.symm),two]
  have nz : ρ x v ≠ 0 := fun z => nv ((ρ x).injective (z.trans (map_zero _).symm))
  apply mem_cen.mpr
  apply commutatorElement_eq_one_iff_commute.mp
  apply inj
  rw [map_one]
  apply LinearEquiv.toLinearMap_injective
  refine LinearMap.ext_on (irr _ nz) ?_
  rintro _ ⟨g,rfl⟩
  change ρ ⁅h,x⁆ (ρ g (ρ x v)) = ρ g (ρ x v)
  rw [← mul_apply_eq_comp,← map_mul,← Subgroup.mem_center_iff.mp central g,
    map_mul,mul_apply_eq_comp,eq]

variable [Fintype K] [FiniteDimensional K V] [Finite G]
theorem lifts (irr : Irreducible ρ) (inj : Function.Injective ρ)
    (center : p.ker ≤ Subgroup.center H) {v : V} (nv : v ≠ 0) (x : H) :
    (cen x).index ≤ (cen (p x)).index * ((Fintype.card K)^finrank K V)^2 := by
  let : Fintype V := @Fintype.ofFinite _ (finiteSpace K V)
  let f : H → (G ⧸ cen (p x)) × V × V :=
    fun g => (p g,ρ g v,ρ g (ρ x v))
  have le := records (J:=cen x) f (by
    intro a b eq
    obtain ⟨first,second,third⟩ := (show _ ∧ _ ∧ _ from
      ⟨congrArg Prod.fst eq,congrArg (fun z => z.2.1) eq,congrArg (fun z => z.2.2) eq⟩)
    apply detect irr inj center _ nv (image_equal ρ second) (image_equal ρ third)
    rw [map_mul,map_inv]
    exact QuotientGroup.eq.mp first)
  rwa [Nat.card_prod,Nat.card_prod,← Subgroup.index_eq_card,Nat.card_eq_fintype_card (α:=V),
    Module.card_fintype (finBasis K V),Fintype.card_fin,← sq] at le

end BabaiDiameter.ClassSize
