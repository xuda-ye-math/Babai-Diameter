import BabaiDiameter.Orders.Divisors
import BabaiDiameter.Orders.Unitary

/-! Passing from the linear and unitary order formulas to the same two lower estimates. -/
set_option autoImplicit false
namespace BabaiDiameter.Orders
open Finset
variable {q n a d m : ℕ}

variable {g : ℕ}

theorem psl (hq : 2 ≤ q) (hn : 2 ≤ n) (pos : 0 < g)
    (eq : g = q^(n*(n-1)/2) * (∏ i ∈ Icc 2 n, (q^i-1)) / Nat.gcd n (q-1)) :
    q^n ≤ g*4 ∧ q^(n*(n-1)) ≤ g*q^3 := by
  have size : q^(n*(n-1)) ≤ g*(2*Nat.gcd n (q-1)) := by
    calc
      _ = q^(n*(n-1)/2) * q^(n*(n-1)/2) := by rw [← pow_add,← two_mul,twice]
      _ ≤ _ := (Nat.mul_le_mul_left _ (linear hq (by omega : 1 ≤ n))).trans
        (divide pos eq (Nat.gcd_pos_of_pos_left _ (by omega)))
  exact bounds hq hn size ((Nat.gcd_le_right _ (by omega)).trans (by omega))
    (Nat.gcd_le_left _ (by omega))

theorem psu (hq : 2 ≤ q) (hn : 2 ≤ n)
    (eq : (g:ℤ) * Nat.gcd n (q+1) =
      (q:ℤ)^(n*(n-1)/2) * ∏ i ∈ Icc 2 n, ((q:ℤ)^i-(-1)^i)) :
    q^n ≤ g*4 ∧ q^(n*(n-1)) ≤ g*q^3 := by
  exact bounds hq hn ((unitary hq (by omega) eq).trans
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))))
    (Nat.gcd_le_right _ (by omega)) (Nat.gcd_le_left _ (by omega))

end BabaiDiameter.Orders
