import BabaiDiameter.Recording.Observations

/-! Counting the image of a ball under commutation by an element of small rank. -/
set_option autoImplicit false
namespace BabaiDiameter.Recording
open Module Real Vtlean.NonVN Natural Mixing Incidence Observe Decay
open scoped commutatorElement
variable {H G K V : Type*} [Group H] [Group G] [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype G] [Fintype K] {p : H →* G} {ρ : H →* (V ≃ₗ[K] V)}
  {B : BallSystem G} {s t : ℝ} {μ : Law H} (a : Cover p ρ)

include a
theorem tiny_set (sp : Spread ρ μ) (short : Short p B t μ) (ht : 0 ≤ t) (hs : 0 ≤ s)
    {D : Finset G} (ne : D.Nonempty) (inside : D ⊆ B.sets s)
    (lifts : ∀ d ∈ D, ∃ y, p y = d ∧ Tiny ρ y) :
    log D.card ≤ 3/4 * log (B.sets (3*s+6*t)).card + 2 := by
  let : Nonempty D := ne.to_subtype
  choose y eq low using (fun d : D => lifts d.val d.property)
  have inj : Function.Injective y := by
    intro u v h
    exact Subtype.ext ((eq u).symm.trans ((congrArg p h).trans (eq v)))
  have bound := count_letters a.irreducible a.injective a.center.le (by linarith [a.high])
    sp short ht hs low (fun d => by rw [eq d]; exact inside d.property) inj
  rwa [Fintype.card_coe] at bound

theorem commutators [DecidableEq G] (sp : Spread ρ μ) (short : Short p B t μ)
    (ht : 0 ≤ t) (hs : 0 ≤ s) {z : H} (hz : p z ∈ B.sets s)
    (upper : weight ρ z ≤ finrank K V/2^23) :
    log ((B.sets s).image (fun g => ⁅g,p z⁆)).card ≤
      3/4 * log (B.sets (12*s+6*t)).card + 2 := by
  rw [show 12*s = 3*(4*s) by ring]
  apply tiny_set a sp short ht (show 0 ≤ 4*s by positivity)
  · exact (Finset.card_pos.mp (B.positive hs)).image _
  · intro d hd
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hd
    exact B.mono (by linarith : 2*s+2*s ≤ 4*s) (B.commutator hs hs hg hz)
  · intro d hd
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨x,rfl⟩ := a.onto g
    refine ⟨⁅x,z⁆,map_commutatorElement _ _ _,?_⟩
    rw [Tiny]
    linarith only [weight_comm ρ x z,upper]


end BabaiDiameter.Recording
