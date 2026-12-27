import BabaiDiameter.Exceptional.Quotient
import CFSG.LieType.Chevalley.EvenF4AutomorphismNormalForm

/-! In even characteristic the exceptional graph automorphism doubles the field exponent. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.Blueprint.Chevalley

theorem four_even {f : ℕ} (hf : 1 ≤ f) {K : Type} [Field K] [Finite K]
    [CharP K ReeTag.F4.prime] (c : Nat.card K = 2 ^ f) :
    (inn (adjointGroup .F4 K)).index = 2 * f := by
  obtain ⟨_,_,⟨θ,_,onto,ker⟩,_⟩ := even_F4_exact_automorphism_normal_form hf K c
  let : NeZero (2*f) := ⟨by omega⟩
  exact cyclic θ onto ker

end BabaiDiameter.Exceptional
