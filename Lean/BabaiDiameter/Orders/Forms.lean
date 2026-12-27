import BabaiDiameter.Orders.Divisors

/-! Uniform lower bounds for the orders of symplectic and orthogonal groups. -/
set_option autoImplicit false
namespace BabaiDiameter.Orders
open Finset
variable {q n a d m : ℕ}

def exponent (n : ℕ) := n*(n-1)+(n-1)^2

theorem form_bounds {g r : ℕ} (hq : 2 ≤ q)
    (big : exponent n ≤ r) (enough : n+3 ≤ r)
    (h : q^r ≤ g*(2*d)) (cap : d ≤ 4) :
    q^n ≤ g*4 ∧ q^(exponent n) ≤ g*q^3 := by
  have a : q^r ≤ g*q^3 := h.trans (Nat.mul_le_mul_left _
    ((Nat.mul_le_mul_left 2 cap).trans (Nat.pow_le_pow_left hq 3)))
  exact ⟨(subtract_loss hq a enough).trans (Nat.le_mul_of_pos_right g (by decide)),
    (Nat.pow_le_pow_right (by omega) big).trans a⟩

theorem bc {g : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) (pos : 0 < g)
    (eq : g = q^(n^2) * (∏ i ∈ Icc 1 n, (q^(2*i)-1)) / Nat.gcd 2 (q-1)) :
    q^n ≤ g*4 ∧ q^(exponent n) ≤ g*q^3 := by
  have size : q^(n^2+n^2) ≤ g*(2*Nat.gcd 2 (q-1)) := by
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ (symplectic hq n)).trans (divide pos eq (by positivity))
  apply form_bounds hq _ _ size ((Nat.gcd_le_left _ (by decide)).trans (by decide))
  · exact Nat.add_le_add (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..))
      (Nat.pow_le_pow_left (Nat.sub_le ..) _)
  · nlinarith

theorem even_dim {g w : ℕ} (hq : 2 ≤ q) (hn : 4 ≤ n) (pos : 0 < g)
    (hw : 1 ≤ w)
    (eq : g = q^(n*(n-1)) * w * (∏ i ∈ Icc 1 (n-1), (q^(2*i)-1)) / Nat.gcd 4 w) :
    q^n ≤ g*4 ∧ q^(exponent n) ≤ g*q^3 := by
  have size : q^(exponent n) ≤ g*(2*Nat.gcd 4 w) := by
    rw [exponent,pow_add]
    exact (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hw) (symplectic hq (n-1))).trans
      (divide pos eq (by positivity))
  apply form_bounds hq le_rfl _ size (Nat.gcd_le_left _ (by decide))
  unfold exponent
  have t : 3 ≤ n - 1 := by omega
  nlinarith

end BabaiDiameter.Orders
