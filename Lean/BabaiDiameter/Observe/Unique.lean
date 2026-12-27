import BabaiDiameter.Observe.Columns

/-! For small-rank letters, the observed product has a unique lift of small rank. -/
set_option autoImplicit false
namespace BabaiDiameter.Observe
open Incidence Incidence.Port Mixing Module Submodule Natural Flags
variable {b : ℕ} {H G K V : Type*} [Group H] [Group G] [Field K] [AddCommGroup V] [Module K V]

def Tiny (ρ : H →* (V ≃ₗ[K] V)) (x : H) : Prop := weight ρ x ≤ finrank K V/2^22

variable {ρ : H →* (V ≃ₗ[K] V)} {x y : H} {p : H →* G}

theorem Tiny.dual_inv [FiniteDimensional K V] (a : Tiny ρ x) : Tiny (dual ρ) x⁻¹ := by
  rw [Tiny,dual_weight,weight_inv,dual_dim]
  exact a

variable [FiniteDimensional K V]

theorem tiny_product {y : Port → H} (small : ∀ i, Tiny ρ (y i)) (g : Port → H) :
    weight ρ (product y g) ≤ 3*(finrank K V:ℝ)/2^22 := by
  have e (i : Port) : weight ρ (letter y g i) ≤ finrank K V/2^22 :=
    (weight_conj ρ (g i) (y i)).le.trans (small i)
  rw [product]
  apply (weight_mul _ _ _).trans
  linarith only [weight_mul ρ (letter y g first) (letter y g middle),e first,e middle,e last]

theorem unique (irr : OrbitSize.Irreducible ρ) (inj : Function.Injective ρ)
    (center : p.ker ≤ Subgroup.center H) (pos : 0 < (finrank K V:ℝ)) {z y : Port → H}
    (sy : ∀ i, Tiny ρ (y i)) (sz : ∀ i, Tiny ρ (z i)) {g : Port → H}
    (eq : p (product y g) = p (product z g)) : product y g = product z g := by
  have ce : product y g * (product z g)⁻¹ ∈ Subgroup.center H := by
    apply center
    rw [MonoidHom.mem_ker,map_mul,map_inv,eq,mul_inv_cancel]
  have low : weight ρ (product y g * (product z g)⁻¹) < finrank K V := by
    apply lt_of_le_of_lt (weight_mul _ _ _)
    rw [weight_inv]
    linarith only [tiny_product sy g,tiny_product sz g,pos]
  exact mul_inv_eq_one.mp (inj ((trivial_central irr ce low).trans (map_one ρ).symm))


end BabaiDiameter.Observe
