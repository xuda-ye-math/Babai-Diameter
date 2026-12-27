import BabaiDiameter.Models.Exact
import BabaiDiameter.Orders.Parts
import CFSG.Timmesfeld.Orders.ClassicalOmega

/-! The two even-dimensional orthogonal groups over fields of characteristic two. -/
set_option autoImplicit false
namespace BabaiDiameter.Models
open Orders CFSG.Open CFSG.Timmesfeld.ClassicalOrders
variable {G : Type} [Group G] {n f : ℕ}

theorem plus_two (h : StatedClassicalModel G .POmegaPlus n 2 f) :
    Size G n (2^f) (exponent n) := by
  obtain ⟨⟨hp,hf,hn⟩,K,_,_,hk,⟨e⟩⟩ := h
  change 4 ≤ n at hn
  let := Fintype.ofFinite K
  let : CharP K 2 := charP_of_card_eq_prime_pow (p:=2) (f:=f)
    (by rw [← Nat.card_eq_fintype_card,hk])
  have hw : 1 ≤ (2^f)^n - 1 := by
    have := (field hp hf).trans (Nat.le_self_pow (by omega : n ≠ 0) _)
    omega
  apply exact_order (field hp hf) hn hw
  rw [Nat.card_congr e.toEquiv,card_statedProj_statedOmega_quadPlus hn,
    hk,Nat.cast_sub (by omega : 1 ≤ (2^f)^n),Nat.cast_pow (2^f : ℕ) n,Nat.cast_one]

theorem minus_two (h : StatedClassicalModel G .POmegaMinus n 2 f) :
    Size G n (2^f) (exponent n) := by
  obtain ⟨⟨hp,hf,hn⟩,K,_,_,hk,b,c,irr,⟨e⟩⟩ := h
  let := Fintype.ofFinite K
  let : CharP K 2 := charP_of_card_eq_prime_pow (p:=2) (f:=f)
    (by rw [← Nat.card_eq_fintype_card,hk])
  apply exact_order (field hp hf) hn (Nat.succ_pos ((2^f)^n))
  rw [Nat.card_congr e.toEquiv,card_statedProj_statedOmega_quadMinus hn irr,hk,
    Nat.cast_succ,Nat.cast_pow (2^f : ℕ) n]

end BabaiDiameter.Models
