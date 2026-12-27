import BabaiDiameter.Orders.Parts
import BabaiDiameter.Stated.Cover

/-! Converting explicit order inequalities into a uniform matrix-density bound. -/
set_option autoImplicit false
namespace BabaiDiameter.Orders
open Finset
variable {q n a d m : ℕ}

open Real (log log_le_log log_nonneg log_pow)
variable {G : Type} [Group G] [Finite G]

theorem Size.density (h : Size G n q a) (hq : 2 ≤ q) {b : ℕ}
    (big : 2*d^2*b+15 ≤ 5*a) : Stated.Dense G d (q^b) := by
  have pos : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  have gp : (0:ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  have l : 0 ≤ log q := log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have k := log_le_log (show (0:ℝ) < (q:ℝ)^a by positivity)
    (show (q:ℝ)^a ≤ (Nat.card G:ℝ)*q^3 by exact_mod_cast h.2)
  rw [log_pow,Real.log_mul gp.ne' (by positivity),log_pow,Nat.cast_ofNat] at k
  have s : 2*(d:ℝ)^2*b+15 ≤ 5*a := by exact_mod_cast big
  unfold Stated.Dense
  rw [Nat.cast_pow,log_pow]
  linarith only [k,mul_le_mul_of_nonneg_right s l]

theorem Size.linear_density (h : Size G n q (n*(n-1))) (hq : 2 ≤ q) (hn : 10 ≤ n)
    {b : ℕ} (hb : b ≤ 2) : Stated.Dense G n (q^b) := by
  apply h.density hq
  have t : n ≤ n*n := Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.mul_sub_left_distrib,mul_one]
  nlinarith [Nat.sub_add_cancel t,Nat.mul_le_mul_left (2*n^2) hb]

theorem Size.form_density (h : Size G n q (exponent n)) (hq : 2 ≤ q) (hn : 20 ≤ n)
    (hd : d ≤ 2*n+1) : Stated.Dense G d q := by
  rw [← pow_one q]
  apply h.density hq
  have t : n ≤ n*n := Nat.le_mul_of_pos_right _ (by omega)
  have e : (n-1)^2 + 2*n = n^2 + 1 := by
    nlinarith [congrArg (fun x : ℕ => x^2) (Nat.sub_add_cancel (show 1 ≤ n by omega)),
      Nat.sub_add_cancel (show 1 ≤ n by omega)]
  rw [exponent,Nat.mul_sub_left_distrib]
  simp only [mul_one]
  nlinarith [Nat.sub_add_cancel t,Nat.pow_le_pow_left hd 2]

end BabaiDiameter.Orders
