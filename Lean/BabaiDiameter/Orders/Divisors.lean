import BabaiDiameter.Orders.Products

/-! Recording the loss from projectivization without computing a greatest common divisor. -/
set_option autoImplicit false
namespace BabaiDiameter.Orders
open Finset
variable {q n a d m : ℕ}

variable {g r e : ℕ}

theorem subtract_loss (hq : 2 ≤ q) (h : q^a ≤ g * q^d) (he : e+d ≤ a) :
    q^e ≤ g := by
  apply le_of_mul_le_mul_right _ (show 0 < q^d from pow_pos (by omega) d)
  rw [← pow_add]
  exact (Nat.pow_le_pow_right (by omega) he).trans h

theorem divide (pos : 0 < g) (eq : g = m / d) (nz : 0 < d) :
    m ≤ g * (2*d) := by
  have h := (Nat.lt_mul_div_succ m nz).le
  rw [← eq,mul_comm] at h
  rw [← mul_assoc]
  exact h.trans (Nat.mul_le_mul_right _ (by omega))

theorem bounds (hq : 2 ≤ q) (hn : 2 ≤ n) (h : q^(n*(n-1)) ≤ g * (2*d))
    (cap : d ≤ q+1) (lo : d ≤ n) :
    q^n ≤ g*4 ∧ q^(n*(n-1)) ≤ g*q^3 := by
  have loss : q^(n*(n-1)) ≤ g*q^3 := by
    apply h.trans
    apply Nat.mul_le_mul_left
    nlinarith [Nat.mul_le_mul_left (q^2) hq]
  constructor
  · rcases hn.eq_or_lt with rfl|lt
    · exact h.trans (Nat.mul_le_mul_left _ (by omega))
    apply le_trans _ (Nat.le_mul_of_pos_right g (by decide : 0 < 4))
    apply subtract_loss hq loss
    rw [Nat.mul_sub_left_distrib,mul_one]
    have := Nat.mul_le_mul_left n lt
    omega
  · exact loss

end BabaiDiameter.Orders
