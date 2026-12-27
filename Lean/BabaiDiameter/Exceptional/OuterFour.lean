import BabaiDiameter.Exceptional.Four
import CFSG.LieType.Chevalley.ExceptionalG2F4ModelSchreier
import CFSG.LieType.Chevalley.OddF4G2AutomorphismNormalForm
import CFSG.LocalAnalysis.ComponentInitial.DiagonalSemilinear

/-! Uniform outer automorphism estimate for the two characteristics of F4. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LieType.Ree CFSG.LocalAnalysis.ComponentInitial

theorem four_outer (h : ChevalleyExceptionalModel G .F4 p f) : (inn G).index ≤ 2*f := by
  obtain ⟨⟨hp,hf,_⟩,hm⟩ := h
  obtain ⟨K,_,_,c,⟨e⟩⟩ := nonempty_mulEquiv_adjointGroup .F4 (q:=p^f) hm
  have eq : (inn G).index = (inn (adjointGroup .F4 K)).index :=
    Nat.card_congr (CFSG.ComponentClassification.OuterAutomorphisms.equivalence e).toEquiv
  rw [eq]
  rcases eq_or_ne p 2 with rfl | hp2
  · have : CharP K ReeTag.F4.prime := finite_field_prime_power_characteristic hp hf c
    exact (four_even hf c).le
  obtain ⟨_,θ,_,onto,ker,_⟩ :=
    odd_F4_and_nonexceptional_G2_automorphism_normal_form hp hp2 hf K c .F4 (Or.inl rfl)
  rw [quotient θ onto ker,(card_ringAut_and_isCyclic hp K c).1]
  omega

end BabaiDiameter.Exceptional
