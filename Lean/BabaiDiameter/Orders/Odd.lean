import BabaiDiameter.Orders.Parts
import CFSG.Open.StatedDefs
import CFSG.ClassicalInvolution.Orders.Orthogonal

/-! Orthogonal model order estimates over fields of odd characteristic. -/
set_option autoImplicit false
namespace BabaiDiameter.Orders
open CFSG.Open CFSG.ClassicalInvolution
variable {G : Type} [Group G] [Finite G] {n p f : ℕ}

theorem of_odd (h : StatedClassicalModel G .POmegaOdd n p f) :
    Size G n (p^f) (exponent n) := by
  obtain ⟨⟨hp,hf,hn,h2⟩,K,_,_,hk,⟨e⟩⟩ := h
  change 3 ≤ n at hn
  apply bc (field hp hf) (by omega) Nat.card_pos
  rw [Nat.card_congr e.toEquiv,card_statedProj_statedOmega_quadOdd_eq_ordBC hp h2 hk hn,
    ordBC,sq]

theorem plus_odd (h : StatedClassicalModel G .POmegaPlus n p f) (h2 : p ≠ 2) :
    Size G n (p^f) (exponent n) := by
  obtain ⟨⟨hp,hf,hn⟩,K,_,_,hk,⟨e⟩⟩ := h
  change 4 ≤ n at hn
  have hw : 1 ≤ (p^f)^n - 1 := by
    have := (field hp hf).trans (Nat.le_self_pow (by omega : n ≠ 0) _)
    omega
  apply even_dim (field hp hf) hn Nat.card_pos hw
  rw [Nat.card_congr e.toEquiv,card_statedProj_statedOmega_quadPlus_eq_ordD hp h2 hk hn,ordD]

theorem minus_odd (h : StatedClassicalModel G .POmegaMinus n p f) (h2 : p ≠ 2) :
    Size G n (p^f) (exponent n) := by
  obtain ⟨⟨hp,hf,hn⟩,K,_,_,hk,b,c,irr,⟨e⟩⟩ := h
  apply even_dim (field hp hf) hn Nat.card_pos (Nat.succ_pos ((p^f)^n))
  rw [Nat.card_congr e.toEquiv,
    card_statedProj_statedOmega_quadMinus_eq_ordTwistedD hp h2 hk hn irr,ordTwistedD]

end BabaiDiameter.Orders
