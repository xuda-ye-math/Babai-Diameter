import Mathlib.Algebra.BigOperators.Intervals
import BabaiDiameter.Basic

/-! Lower estimates for the products occurring in the orders of the classical groups. -/
set_option autoImplicit false
namespace BabaiDiameter.Orders
open Finset
variable {q n a d m : ℕ}

theorem step (hq : 2 ≤ q) (n : ℕ) : q^n ≤ q^(n+1) - 1 := by
  rw [pow_succ]
  have u : 1 ≤ q^n := Nat.one_le_pow _ _ (by omega)
  have := Nat.mul_le_mul_left (q^n) hq
  omega

theorem twice (n : ℕ) : 2 * (n*(n-1)/2) = n*(n-1) := by
  apply Nat.two_mul_div_two_of_even
  cases n with
  | zero => exact ⟨0,rfl⟩
  | succ k =>
    rw [Nat.succ_sub_one,mul_comm]
    exact Nat.even_mul_succ_self k

theorem linear (hq : 2 ≤ q) (hn : 1 ≤ n) :
    q^(n*(n-1)/2) ≤ ∏ i ∈ Icc 2 n, (q^i-1) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have e : (k+1)*(k+1-1)/2 = k*(k-1)/2+k := by
      have h : (k+1)*(k+1-1) = k*(k-1)+2*k := by
        rw [Nat.succ_sub_one,Nat.mul_sub_left_distrib,mul_one]
        have : k ≤ k*k := Nat.le_mul_of_pos_right _ hk
        nlinarith [Nat.sub_add_cancel this]
      omega
    rw [prod_Icc_succ_top (by omega),e,pow_add]
    exact Nat.mul_le_mul ih (step hq k)

theorem symplectic (hq : 2 ≤ q) (n : ℕ) :
    q^(n^2) ≤ ∏ i ∈ Icc 1 n, (q^(2*i)-1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [prod_Icc_succ_top (by omega),show (k+1)^2 = k^2+(2*k+1) by ring,pow_add]
    apply Nat.mul_le_mul ih
    rw [show 2*(k+1) = 2*k+1+1 by omega]
    exact step hq _

end BabaiDiameter.Orders
