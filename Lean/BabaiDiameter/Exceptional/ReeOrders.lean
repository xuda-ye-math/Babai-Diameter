import BabaiDiameter.Exceptional.Size
import Maroti.Exceptional.AutBound

/-! The three families with a half-Frobenius endomorphism. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

open CFSG.Open CFSG.Blueprint Maroti

theorem order_suzuki (hf : 1 ≤ f) (h : SuzukiModel G 2 f) :
    Order G (2^f) f := by
  have hq := Orders.field Nat.prime_two hf
  have c := (card_suzukiModel h).2.2
  refine order_of_bounds (a:=5) _ hq (by decide) c (self_le_ordSuzuki hq)
    (ordSuzuki_le_pow _) ?_
  have o : (inn G).index ≤ f := (card_outerAut_suzuki h).2
  omega

theorem order_twistedg2 (hf : 1 ≤ f) (h : ReeTitsModel G .twistedG2 3 f) :
    Order G (3^f) f := by
  have hq := Orders.field Nat.prime_three hf
  have c := (card_reeTitsModel_twistedG2 h).2.2
  refine order_of_bounds (a:=7) _ hq (by decide) c (self_le_ordRee hq)
    (ordRee_le_pow _) ?_
  have o : (inn G).index = f := card_outerAut_twistedG2 h
  omega

theorem order_twistedf4 (hf : 1 ≤ f) (h : ReeTitsModel G .twistedF4 2 f) :
    Order G (2^f) f := by
  have hq := Orders.field Nat.prime_two hf
  have c := (card_reeTitsModel_twistedF4 h).2.2
  refine order_of_bounds (a:=26) _ hq (by decide) c (self_le_ordTwistedF4 hq)
    (ordTwistedF4_le_pow _) ?_
  have o : (inn G).index = f := card_outerAut_twistedF4 h
  omega

end BabaiDiameter.Exceptional
