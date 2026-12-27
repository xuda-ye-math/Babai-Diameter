import BabaiDiameter.Linear.Small
import BabaiDiameter.Linear.Frequency
import BabaiDiameter.Foundations.Conjugates
import BabaiDiameter.Escape.Fraction

/-! From a single low-rank element to frequent noncommutation for arbitrary pairs. -/
set_option autoImplicit false
namespace BabaiDiameter.Natural
open Module OrbitSize Escape Real
open scoped commutatorElement
variable {H K V G : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Group G] [Fintype G] [IsSimpleGroup G]
  {ρ : H →* (V ≃ₗ[K] V)} {p : H →* G} (na : ¬ IsMulCommutative G)
  (onto : Function.Surjective p)
  {t : H} (nt : p t ≠ 1) (rt : weight ρ t ≤ finrank K V/10^6)
include na onto nt rt

theorem reduce_rank {x : H} (nx : p x ≠ 1) :
    ∃ u : H, p ⁅x,u⁆ ≠ 1 ∧ weight ρ ⁅x,u⁆ ≤ finrank K V/10^5 := by
  have gen : Subgroup.closure ((Finset.univ : Finset G) : Set G) = ⊤ := by simp
  obtain ⟨g,_,ne⟩ := short_noncommuting_conjugate (S:=Finset.univ) na
    gen (le_refl _) nx nt
  obtain ⟨h,rfl⟩ := onto g
  refine ⟨h*t*h⁻¹,?_,?_⟩
  · rwa [map_commutatorElement,map_mul,map_mul,map_inv]
  · apply (weight_comm _ _ _).trans
    rw [weight_conj]
    linarith only [rt,Nat.cast_nonneg (α:=ℝ) (finrank K V)]

variable [Fintype H] [Fintype K] (a : Large ρ)
  (cen : p.ker ≤ Subgroup.center H) (ker : ρ.ker ≤ p.ker)
include a cen ker

theorem positive_frequency {x y : H} (nx : p x ≠ 1) (ny : p y ≠ 1) :
    1/10^40 ≤ frequency p x y := by
  obtain ⟨u,nu,ru⟩ := reduce_rank na onto nt rt nx
  obtain ⟨v,nv,rv⟩ := reduce_rank na onto nt rt ny
  have non {w : H} (ne : p w ≠ 1) : ρ w ≠ 1 := fun eq =>
    ne (MonoidHom.mem_ker.mp (ker (MonoidHom.mem_ker.mpr eq)))
  have hi := small a cen (non nu) (non nv) ru rv
  rw [← frequency_eq] at hi
  linarith only [hi,frequency_left p x ⁅y,v⁆ u,frequency_right p x y v]

theorem frequent : Frequent G := by
  intro y ny
  obtain ⟨v,rfl⟩ := onto y
  refine ⟨law p,fun x nx => ?_⟩
  obtain ⟨u,rfl⟩ := onto x
  rw [pr_law]
  exact (positive_frequency na onto nt rt a cen ker nx ny).trans_eq (frequency_eq _ _ _)

end BabaiDiameter.Natural
