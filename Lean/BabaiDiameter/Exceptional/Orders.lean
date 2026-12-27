import BabaiDiameter.Exceptional.Size
import BabaiDiameter.Exceptional.OuterFour
import Maroti.Exceptional.AutBound

/-! Order and outer automorphism bounds for ordinary exceptional groups. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

open CFSG.Open CFSG.Blueprint Maroti

theorem order_g2 (h : ChevalleyExceptionalModel G .G2 p f) : Order G (p^f) f := by
  have c : Nat.card G = ordG2 (p^f) := card_chevalleyExceptionalModel h
  have hq := Orders.field h.1.1 h.1.2.1
  refine order_of_bounds (a:=14) _ hq (by decide) c ?_ (ordG2_le_pow _) ?_
  · have := six_mul_le_ordG2 hq
    omega
  · have o : (inn G).index ≤ 2*f := (card_outerAut_G2 h).2
    omega

theorem order_f4 (h : ChevalleyExceptionalModel G .F4 p f) : Order G (p^f) f := by
  have c : Nat.card G = ordF4 (p^f) := card_chevalleyExceptionalModel h
  have hq := Orders.field h.1.1 h.1.2.1
  refine order_of_bounds (a:=52) _ hq (by decide) c ?_ (ordF4_le_pow _) ?_
  · have := six_mul_le_ordF4 hq
    omega
  · have o : (inn G).index ≤ 2*f := four_outer h
    omega

theorem order_e6 (h : ChevalleyExceptionalModel G .E6 p f) : Order G (p^f) f := by
  have c : Nat.card G = ordE6 (p^f) := card_chevalleyExceptionalModel h
  have hq := Orders.field h.1.1 h.1.2.1
  refine order_of_bounds (a:=78) _ hq (by decide) c ?_ (ordE6_le_pow _) ?_
  · have := six_mul_le_ordE6 hq
    omega
  · exact (card_outerAut_E6 h).2

theorem order_e7 (h : ChevalleyExceptionalModel G .E7 p f) : Order G (p^f) f := by
  have c : Nat.card G = ordE7 (p^f) := card_chevalleyExceptionalModel h
  have hq := Orders.field h.1.1 h.1.2.1
  refine order_of_bounds (a:=133) _ hq (by decide) c ?_ (ordE7_le_pow _) ?_
  · have := six_mul_le_ordE7 hq
    omega
  · have o : (inn G).index ≤ 2*f := (card_outerAut_E7 h).2
    omega

theorem order_e8 (h : ChevalleyExceptionalModel G .E8 p f) : Order G (p^f) f := by
  have c : Nat.card G = ordE8 (p^f) := card_chevalleyExceptionalModel h
  have hq := Orders.field h.1.1 h.1.2.1
  refine order_of_bounds (a:=248) _ hq (by decide) c ?_ (ordE8_le_pow _) ?_
  · have := six_mul_le_ordE8 hq
    omega
  · have o : (inn G).index ≤ f := (card_outerAut_E8 h).2
    omega

end BabaiDiameter.Exceptional
