import BabaiDiameter.Orders.Parts
import CFSG.Open.StatedDefs
import CFSG.LocalAnalysis.ComponentInitial.LinearModelOuterTwoPart
import CFSG.LocalAnalysis.ComponentInitial.SymplecticModelOuterTwoPart
import CFSG.LocalAnalysis.ComponentInitial.UnitaryModelOuterTwoPart

/-! Linear, unitary and symplectic model estimates including the outer automorphism index. -/
set_option autoImplicit false
namespace BabaiDiameter.Orders
open CFSG.Open CFSG.LocalAnalysis.ComponentInitial
variable {G : Type} [Group G] [Finite G] {n p f : ℕ}

theorem of_linear (h : StatedClassicalModel G .PSL n p f) :
    Size G n (p^f) (n*(n-1)) ∧ Outer G n f := by
  obtain ⟨eq,_,_,two,more⟩ := linear_model_outer_two_part_bound G n p f h
  obtain ⟨hp,hf,hn,_⟩ := h.1
  exact ⟨psl (field hp hf) hn Nat.card_pos eq,linear_outer hn hf two more⟩

omit [Finite G] in
theorem of_unitary (h : StatedClassicalModel G .PSU n p f) :
    Size G n (p^f) (n*(n-1)) ∧ Outer G n f := by
  obtain ⟨eq,_,ord,_⟩ := unitary_model_outer_two_part_bound G n p f h
  obtain ⟨hp,hf,hn,_⟩ := h.1
  change 3 ≤ n at hn
  refine ⟨psu (field hp hf) (by omega) eq,?_⟩
  exact by_dvd hf (Nat.gcd_pos_of_pos_left (p^f+1) (by omega)) (Nat.gcd_le_left _ (by omega))
    (dvd_of_eq ord)

theorem of_symplectic (h : StatedClassicalModel G .PSp n p f) :
    Size G n (p^f) (exponent n) ∧ Outer G n f := by
  obtain ⟨eq,ord,_⟩ := symplectic_model_outer_two_part_bound G n p f h
  obtain ⟨hp,hf,hn,_⟩ := h.1
  refine ⟨bc (field hp hf) hn Nat.card_pos eq,?_⟩
  exact by_dvd hf (Nat.gcd_pos_of_pos_left (p^f-1) (by decide : 0 < 2))
    ((Nat.gcd_le_left _ (by decide)).trans hn) ord

end BabaiDiameter.Orders
