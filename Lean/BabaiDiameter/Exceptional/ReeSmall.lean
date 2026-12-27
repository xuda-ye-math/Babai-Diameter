import BabaiDiameter.Exceptional.Triples
import CFSG.LieType.Ree.SmallReeFrattini
import CFSG.LieType.Ree.SmallReeModelSchreier

/-! The three root coordinates of the small Ree group give a polarized pairing. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

open CFSG.Blueprint CFSG.LieType.Ree

theorem small_root [Finite K] [CharP K ReeTag.G2.prime] {a : ℕ}
    (c : Nat.card K = 3^(2*a+1)) (h : Sections.Degree (ReeTag.G2.reeGamma K a) d) :
    Nat.card K ≤ 2*d^2+1 := by
  have le : ReeTag.G2.reeFixedPosUnipotent K a ≤ ReeTag.G2.reeGamma K a := inf_le_right
  let u := fun x y z => Subgroup.inclusion le (ReeTag.smallReeCoordU c x y z)
  have t : Nat.card K ≤ d^2 := by
    apply triples u (smallReeSigma a) smallReeSigma_zero _ _ h
    · intro x y z s v w
      simp only [u,← map_mul,ReeTag.smallReeCoordU_mul c]
    · intro b hb
      have eq : u 0 0 b = u 0 0 0 := by
        rw [hb]
        simp only [u,ReeTag.smallReeCoordU_zero c,map_one]
      exact (ReeTag.smallReeCoordU_injective c (Subgroup.inclusion_injective le eq)).2.2
  omega

theorem small_growth (h : ReeTitsModel G .twistedG2 3 f) : Growth G 1 (3^f) := by
  have iso := (small_Ree_model_Schreier G 3 f h).2.2.2.2
  obtain ⟨_,a,rfl,K,_,_,k,hw⟩ := h
  let : Fintype K := Fintype.ofFinite _
  let : CharP K ReeTag.G2.prime := charP_of_card_eq_prime_pow (f:=2*a+1)
    (by rw [← Nat.card_eq_fintype_card,k]; rfl)
  obtain ⟨e⟩ := iso a K rfl k hw
  exact of_larger e k.ge (fun _ m => small_root k m)

end BabaiDiameter.Exceptional
