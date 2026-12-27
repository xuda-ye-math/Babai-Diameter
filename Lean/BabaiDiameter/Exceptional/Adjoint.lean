import BabaiDiameter.Exceptional.Root
import CFSG.LieType.Chevalley.RootPairCommonField

/-! A single simple root in the adjoint group gives the field size estimate. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

theorem adjoint [Finite K] {τ : Tag} (i : Fin τ.rank)
    (h : Sections.Degree (adjointGroup τ K) d) : Nat.card K ≤ 2*d^2+1 := by
  apply root (adjX τ K i) (adjD τ K i) _ _ (adjX_injective i) _ h
  · intro a b
    exact Subtype.ext (xUnit_add i a b)
  · exact Subtype.ext (xUnit_zero i)
  · intro u c
    exact Subtype.ext (torusElt_mul_xUnit_mul_inv i u c)

end BabaiDiameter.Exceptional
