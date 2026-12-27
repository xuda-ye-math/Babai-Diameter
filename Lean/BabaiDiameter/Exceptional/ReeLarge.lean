import BabaiDiameter.Exceptional.Root
import CFSG.LieType.Ree.LargeReeModelSchreier

/-! Transfer of the degree estimate along the large Ree fixed-point isomorphism. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

open CFSG.Blueprint CFSG.LieType.Ree

theorem large_growth (h : ReeTitsModel G .twistedF4 2 f)
    (r : ∀ {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime] {a d : ℕ},
      Nat.card K = 2^(2*a+1) → Sections.Degree (ReeTag.F4.reeGamma K a) d →
        Nat.card K ≤ 2*d^2+1) : Growth G 1 (2^f) := by
  have iso := (ReeTag.large_Ree_model_Schreier G 2 f h).2.2.2.2.2
  obtain ⟨_,a,rfl,K,_,_,k,hw⟩ := h
  let : Fintype K := Fintype.ofFinite _
  let : CharP K ReeTag.F4.prime := charP_of_card_eq_prime_pow (f:=2*a+1)
    (by rw [← Nat.card_eq_fintype_card,k]; rfl)
  obtain ⟨e⟩ := iso a K rfl k hw
  exact of_larger e k.ge (fun _ m => r k m)

end BabaiDiameter.Exceptional
