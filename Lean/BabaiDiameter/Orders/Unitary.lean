import BabaiDiameter.Orders.Products

/-! A lower bound for the signed unitary order product. -/
set_option autoImplicit false
namespace BabaiDiameter.Orders
open Finset
variable {q n a d m : ℕ}

theorem signed (hq : 2 ≤ q) (hn : 1 ≤ n) :
    ((q:ℤ)^(n*(n-1)/2)) ≤ ∏ i ∈ Icc 2 n, ((q:ℤ)^i-(-1)^i) := by
  have h := linear hq hn
  have z : (q:ℤ)^(n*(n-1)/2) ≤ ((∏ i ∈ Icc 2 n, (q^i-1) : ℕ):ℤ) := by
    exact_mod_cast h
  rw [Nat.cast_prod] at z
  apply z.trans
  generalize Icc 2 n = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj,prod_insert hj]
    have h1 : ((q^j-1:ℕ):ℤ) ≤ (q:ℤ)^j-(-1)^j := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)),Nat.cast_pow,Nat.cast_one]
      rcases neg_one_pow_eq_or ℤ j with eq|eq <;> rw [eq]; omega
    exact mul_le_mul h1 ih (by positivity) ((Nat.cast_nonneg _).trans h1)

theorem unitary (hq : 2 ≤ q) (hn : 1 ≤ n) {g : ℕ}
    (eq : (g:ℤ) * d = (q:ℤ)^(n*(n-1)/2) * ∏ i ∈ Icc 2 n, ((q:ℤ)^i-(-1)^i)) :
    q^(n*(n-1)) ≤ g*d := by
  have h : (q:ℤ)^(n*(n-1)) ≤ (g:ℤ)*d := by
    rw [eq]
    calc
      _ = (q:ℤ)^(n*(n-1)/2) * (q:ℤ)^(n*(n-1)/2) := by
        rw [← pow_add,← two_mul,twice]
      _ ≤ _ := mul_le_mul_of_nonneg_left (signed hq hn) (by positivity)
  exact_mod_cast h

end BabaiDiameter.Orders
