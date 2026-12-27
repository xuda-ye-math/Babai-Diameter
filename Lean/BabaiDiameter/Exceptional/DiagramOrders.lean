import BabaiDiameter.Exceptional.Size
import BabaiDiameter.Exceptional.OuterTwisted
import Maroti.Exceptional.AutBound

/-! Order and outer automorphism bounds for diagram-twisted exceptional groups. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

open CFSG.Open CFSG.Blueprint Maroti

theorem order_twistede6 (h : ChevalleyExceptionalModel G .twistedE6 p f) : Order G (p^f) f := by
  have c : Nat.card G = ordTwistedE6 (p^f) := card_chevalleyExceptionalModel h
  have hq := Orders.field h.1.1 h.1.2.1
  refine order_of_bounds (a:=78) _ hq (by decide) c ?_ (ordTwistedE6_le_pow _) ?_
  · have := six_mul_le_ordTwistedE6 hq
    omega
  · exact twisted_outer h

theorem order_trialityd4 (h : ChevalleyExceptionalModel G .trialityD4 p f) : Order G (p^f) f := by
  have c : Nat.card G = ordTrialityD4 (p^f) := card_chevalleyExceptionalModel h
  have hq := Orders.field h.1.1 h.1.2.1
  refine order_of_bounds (a:=28) _ hq (by decide) c ?_ (ordTrialityD4_le_pow _) ?_
  · have := six_mul_le_ordTrialityD4 hq
    omega
  · have o : (inn G).index = 3*f := card_outerAut_trialityD4 h
    omega

end BabaiDiameter.Exceptional
