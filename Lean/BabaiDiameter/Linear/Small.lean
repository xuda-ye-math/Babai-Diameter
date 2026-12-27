import BabaiDiameter.Linear.Central
import BabaiDiameter.OrbitSize.Collision

/-! A positive noncommutation probability for two elements of small rank. -/
set_option autoImplicit false
namespace BabaiDiameter.Natural
open Module OrbitSize
open scoped commutatorElement
variable {H K V G : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Group G] {ρ : H →* (V ≃ₗ[K] V)} {p : H →* G} {x y : H}

theorem detect_or_collide (irr : Irreducible ρ) (cen : p.ker ≤ Subgroup.center H)
    (low : 2*weight ρ y < finrank K V) {v : V} (hv : v ∈ moved ρ y)
    (φ : V →ₗ[K] K) (g : H) (hit : φ (delta ρ x (ρ g v)) ≠ 0) :
    ⁅p x,p g*p y*(p g)⁻¹⁆ ≠ 1 ∨ Collide ρ (moved ρ y) (moved ρ x) g := by
  by_cases he : ⁅p x,p g*p y*(p g)⁻¹⁆ = 1
  · right
    have lift := commute_lifts (x:=x) (y:=g*y*g⁻¹) irr cen
      (by rwa [weight_conj]) (by rwa [map_mul,map_mul,map_inv])
    have mem : ρ g v ∈ moved ρ (g*y*g⁻¹) := by
      rw [moved_conj]
      exact ⟨v,hv,rfl⟩
    have other := commuted_mem lift mem
    rw [moved_conj] at other
    obtain ⟨u,hu,eu⟩ := other
    refine ⟨⟨u,hu⟩,?_,⟨_,⟨ρ g v,rfl⟩⟩,eu⟩
    change u ≠ 0
    intro zero
    apply hit
    rw [← eu,zero,map_zero,map_zero]
  · exact Or.inl he

variable [Fintype H] [Fintype K]

theorem small (a : Large ρ) (cen : p.ker ≤ Subgroup.center H)
    (nx : ρ x ≠ 1) (ny : ρ y ≠ 1)
    (rx : weight ρ x ≤ finrank K V/10^5) (ry : weight ρ y ≤ finrank K V/10^5) :
    1/10^8 ≤ (unif H).pr (fun g => ⁅p x,p g*p y*(p g)⁻¹⁆ ≠ 1) := by
  obtain ⟨v,hv⟩ := delta_ne ρ ny
  obtain ⟨φ,hφ⟩ := delta_form ρ nx
  have low : 2*weight ρ y < finrank K V := by linarith only [a.high,ry]
  have hi := a.coefficient hv hφ
  have sub := (unif H).pr_le_add
    (detect_or_collide (x:=x) a.irr cen low (show delta ρ y v ∈ moved ρ y from ⟨v,rfl⟩) φ)
  have le := a.rare (U:=moved ρ y) (D:=moved ρ x) (by
    change weight ρ y + weight ρ x ≤ _
    linarith only [rx,ry,a.high])
  simp only [LinearMap.comp_apply] at hi
  linarith only [hi,sub,le]

end BabaiDiameter.Natural
