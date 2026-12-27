import BabaiDiameter.Exceptional.ReeLarge
import BabaiDiameter.CrossDegree.Linear
import CFSG.LieType.Ree.LargeReeInvolutionCentralizersParabolicOne

/-! An embedded rank-one subgroup controls the degree for large Ree groups. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

open CFSG.LieType.Ree CFSG.LieType.Ree.LargeReeInvolution

theorem large_root [Finite K] [CharP K ReeTag.F4.prime] {a : ℕ}
    (k : Nat.card K = 2^(2*a+1)) (h : Sections.Degree (ReeTag.F4.reeGamma K a) d) :
    Nat.card K ≤ 2*d^2+1 := by
  let e := rankOneEquivSL K a k
  let le := rankOneGroupOne_le_reeGamma k
  let j := (Subgroup.inclusion le).comp e.toMonoidHom
  have inj : Function.Injective j := (Subgroup.inclusion_injective le).comp e.injective
  apply CrossDegree.linear_two h j
  intro x hx i l ne
  have one : x = 1 := inj (hx.trans (map_one j).symm)
  subst x
  exact Matrix.one_apply_ne ne

end BabaiDiameter.Exceptional
