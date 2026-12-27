import BabaiDiameter.Eigen.Invariant

/-! Scalar signatures for normal subgroups and their inertia subgroups. -/
set_option autoImplicit false
namespace BabaiDiameter.Eigen
open Module Submodule OrbitSize Natural
variable {I G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]

variable {D : Subgroup G} [D.Normal] (χ : D → K)

theorem compose_conj (g h : G) (d : D) :
    MulAut.conjNormal (g*h) d = MulAut.conjNormal g (MulAut.conjNormal h d) := by
  rw [map_mul]; rfl

def inertia : Subgroup G where
  carrier := {g | ∀ d, χ (MulAut.conjNormal g d) = χ d}
  one_mem' d := by rw [map_one]; rfl
  mul_mem' {g h} a b d := by rw [compose_conj,a _,b _]
  inv_mem' {g} a d := by
    rw [← a (MulAut.conjNormal g⁻¹ d),← compose_conj,mul_inv_cancel,map_one]
    rfl

noncomputable def signature (q : G ⧸ inertia χ) (d : D) : K :=
  χ (MulAut.conjNormal (Quotient.out q)⁻¹ d)

omit [Field K] in
theorem signature_injective : Function.Injective (signature χ) := by
  intro q r e
  rw [← QuotientGroup.out_eq' q,← QuotientGroup.out_eq' r]
  apply QuotientGroup.eq.mpr
  intro d
  have a := congrFun e (MulAut.conjNormal (Quotient.out r) d)
  simp only [signature,← compose_conj,inv_mul_cancel,map_one] at a
  exact a

variable (ρ : G →* (V ≃ₗ[K] V))

def space : Submodule K V where
  carrier := {v | ∀ d : D, ρ (d:G) v = χ d • v}
  zero_mem' d := by rw [map_zero,smul_zero]
  add_mem' {v w} a b d := by rw [map_add,a,b,smul_add]
  smul_mem' k v a d := by rw [map_smul,a,smul_comm]

theorem transport (g : G) {v : V} (hv : v ∈ space χ ρ) (d : D) :
    ρ (d:G) (ρ g v) = χ (MulAut.conjNormal g⁻¹ d) • ρ g v := by
  have eq := hv (MulAut.conjNormal g⁻¹ d)
  rw [← map_smul,← eq,← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul,
    MulAut.conjNormal_apply,inv_inv]
  group

theorem space_stable :
    Invariant (ρ.comp (inertia χ).subtype) (space χ ρ) := by
  apply invariant_of
  intro g v hv d
  have k := (inertia χ).inv_mem g.property
  exact (transport χ ρ g hv d).trans (by rw [k d]; rfl)

end BabaiDiameter.Eigen
