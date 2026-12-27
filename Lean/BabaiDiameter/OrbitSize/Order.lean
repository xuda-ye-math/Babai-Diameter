import BabaiDiameter.OrbitSize.Spanning
import BabaiDiameter.Density.Coordinates

/-! Orbit size from the order of a quotient acting faithfully up to scalars. -/
set_option autoImplicit false
namespace BabaiDiameter.OrbitSize
open Module Submodule Finset Real
open scoped Classical
variable {H K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Group H] [Fintype H] [Group G] [Fintype G]

noncomputable def orbit (ρ : H →* (V ≃ₗ[K] V)) (v : V) : Finset V :=
  univ.image fun g => ρ g v

variable {ρ : H →* (V ≃ₗ[K] V)} {p : H →* G} {v : V}

omit [FiniteDimensional K V] in
theorem mem (ρ : H →* (V ≃ₗ[K] V)) (v : V) (g : H) : ρ g v ∈ orbit ρ v :=
  mem_image.mpr ⟨g,mem_univ _,rfl⟩

omit [FiniteDimensional K V] in
theorem positive (ρ : H →* (V ≃ₗ[K] V)) (v : V) : 0 < (orbit ρ v).card :=
  card_pos.mpr ⟨_,mem ρ v 1⟩

theorem order (irr : Irreducible ρ) (onto : Function.Surjective p)
    (ker : ρ.ker ≤ p.ker) (nv : v ≠ 0) :
    Fintype.card G ≤ (orbit ρ v).card ^ finrank K V := by
  choose r hr using onto
  obtain ⟨m,hm,e,eq⟩ := spanning (K:=K) (fun g => ρ g v)
  rw [irr v nv] at eq
  let encode : G → Fin m → orbit ρ v :=
    fun x i => ⟨ρ (r x * e i) v,mem ρ v _⟩
  have inj : Function.Injective encode := by
    intro x y h
    have same : ρ (r x) = ρ (r y) := by
      apply LinearEquiv.toLinearMap_injective
      refine LinearMap.ext_on eq ?_
      rintro _ ⟨i,rfl⟩
      have p : ρ (r x * e i) v = ρ (r y * e i) v := congrArg Subtype.val (congrFun h i)
      rw [map_mul,map_mul] at p
      exact p
    have hx : (r x)⁻¹ * r y ∈ ρ.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,same,inv_mul_cancel]
    have hy := MonoidHom.mem_ker.mp (ker hx)
    rwa [map_mul,map_inv,hr,hr,inv_mul_eq_one] at hy
  have card := Fintype.card_le_of_injective encode inj
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] at card
  exact card.trans (Nat.pow_le_pow_right (positive ρ v) hm)

end BabaiDiameter.OrbitSize
