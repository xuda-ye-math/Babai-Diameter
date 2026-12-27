import BabaiDiameter.Orders.Forms
import BabaiDiameter.Carriers.Projective

/-! The characteristic-two orthogonal order bound in integer form. -/
set_option autoImplicit false
namespace BabaiDiameter.Models
open Orders CFSG.Open
variable {G : Type} [Group G] [Fintype G] [IsSimpleGroup G] {n p f : ℕ}
  (na : ¬ IsMulCommutative G)

open Finset
omit [Group G] [Fintype G] [IsSimpleGroup G] in
theorem exact_order {q w : ℕ} (hq : 2 ≤ q) (hn : 4 ≤ n) (hw : 1 ≤ w)
    (eq : (Nat.card G : ℤ) = (q : ℤ)^(n*(n-1)) * w *
      ∏ i ∈ Icc 1 (n-1), ((q:ℤ)^(2*i)-1)) :
    q^n ≤ Nat.card G*4 ∧ q^(Orders.exponent n) ≤ Nat.card G*q^3 := by
  have e : Nat.card G = q^(n*(n-1)) * w * ∏ i ∈ Icc 1 (n-1), (q^(2*i)-1) := by
    apply Nat.cast_injective (R:=ℤ)
    rw [eq,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_prod]
    congr 1
    apply prod_congr rfl
    intro j _
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)),Nat.cast_pow,Nat.cast_one]
  have le : q^(Orders.exponent n) ≤ Nat.card G := by
    rw [e,Orders.exponent,pow_add]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hw) (Orders.symplectic hq (n-1))
  apply Orders.form_bounds hq le_rfl _ (le.trans (Nat.le_mul_of_pos_right _
    (by decide : 0 < 2*1))) (by decide)
  unfold Orders.exponent
  have t : 3 ≤ n - 1 := by omega
  nlinarith

end BabaiDiameter.Models
