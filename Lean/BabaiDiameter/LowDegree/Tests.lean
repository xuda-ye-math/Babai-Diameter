import BabaiDiameter.LowDegree.Spanning
import BabaiDiameter.LowDegree.Lifting

/-! A quadratic number of conjugates suffices to detect every nonidentity element in a central quotient. -/
set_option autoImplicit false
namespace BabaiDiameter.LowDegree
open Module OrbitSize Submodule ClassSize
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
universe u
variable {G H K I : Type*} [Group G] [Group H] [Field K] [Fintype I] [DecidableEq I]
  {π : H →* G} {ρ : H →* Matrix I I K} {x z : G} {m r : ℕ}

def Tests (z : G) (r : ℕ) : Prop :=
  ∃ m ≤ r, ∃ f : Fin m → G, ∀ x : G, (∀ i, Commute x (MulAut.conj (f i) z)) → x = 1

variable [Fintype G] [IsSimpleGroup G] (na : ¬ IsMulCommutative G)
include na

theorem witness (nx : x ≠ 1) (nz : z ≠ 1) :
    ∃ g : G, ¬ Commute x (MulAut.conj g z) := by
  obtain ⟨g,_,ne⟩ := short_noncommuting_conjugate na
    (S:=Finset.univ) (by simp) (le_refl _) nx nz
  exact ⟨g,fun h => ne h.commutator_eq⟩

theorem tests (onto : Function.Surjective π) (cen : π.ker ≤ Subgroup.center H)
    (ker : ρ.ker ≤ π.ker) (nz : z ≠ 1) : Tests z (2*Fintype.card I^2) := by
  obtain ⟨u,nu⟩ := witness na nz nz
  obtain ⟨a,rfl⟩ := onto z
  obtain ⟨b,rfl⟩ := onto u
  let w := ⁅a,MulAut.conj b a⁆
  have nw : π w ≠ 1 := by
    simp only [w,map_commutatorElement,commutatorElement_eq_one_iff_commute,
      MulAut.conj_apply,map_mul,map_inv,ne_eq]
    exact nu
  obtain ⟨m,le,f,det⟩ := span_test ρ w
  let l := fun i => π (f i)
  let r := fun i => π (f i*b)
  refine ⟨m+m,by omega,Fin.append l r,?_⟩
  rintro x
  obtain ⟨g,rfl⟩ := onto x
  intro c
  have first (i : Fin m) : Commute (ρ g) (ρ (MulAut.conj (f i) w)) := by
    have left := c (Fin.castAdd m i)
    have right := c (Fin.natAdd m i)
    rw [Fin.append_left] at left
    rw [Fin.append_right] at right
    unfold w
    rw [map_commutatorElement]
    apply Commute.map _ ρ
    apply lift_pair cen
    · simp only [MulAut.conj_apply,map_mul,map_inv]
      exact left
    · rw [← MulAut.mul_apply,← map_mul (MulAut.conj : H →* MulAut H),MulAut.conj_apply,
        map_mul π,map_mul π (f i*b) a,map_inv π]
      exact right
  by_contra ne
  obtain ⟨t,nt⟩ := witness na ne nw
  obtain ⟨d,rfl⟩ := onto t
  have p := projected ker (det g first d)
  rw [MulAut.conj_apply,map_mul,map_mul,map_inv] at p
  exact nt p

end BabaiDiameter.LowDegree
