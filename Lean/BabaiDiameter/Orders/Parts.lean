import BabaiDiameter.Orders.Forms
import BabaiDiameter.Orders.Linear
import BabaiDiameter.FactorAction.Inner

/-! Common rank, density and outer automorphism estimates for a stated classical model. -/
set_option autoImplicit false
namespace BabaiDiameter.Orders
open Finset
variable {q n a d m : ℕ}

variable {G : Type} [Group G] {p f : ℕ}

/-- Both order bounds are needed, since small ranks include arbitrarily large finite fields. -/
def Size (G : Type) (n q a : ℕ) : Prop :=
  q^n ≤ Nat.card G * 4 ∧ q^a ≤ Nat.card G * q^3

def Outer (G : Type) [Group G] (n f : ℕ) : Prop :=
  (FactorAction.inn G).index ≤ 24 * n * f

theorem field (hp : p.Prime) (hf : 1 ≤ f) : 2 ≤ p^f :=
  hp.two_le.trans (Nat.le_self_pow (by omega) p)

theorem by_dvd (hf : 1 ≤ f) (nz : 0 < d) (dc : d ≤ n)
    (h : (FactorAction.inn G).index ∣ 2 * f * d) : Outer G n f := by
  apply (Nat.le_of_dvd (by positivity : 0 < 2*f*d) h).trans
  calc
    _ ≤ 2*f*n := Nat.mul_le_mul_left _ dc
    _ = 2*n*f := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem linear_outer (hn : 2 ≤ n) (hf : 1 ≤ f)
    (two : n = 2 → (FactorAction.inn G).index ∣ f * Nat.gcd n (q-1))
    (more : 3 ≤ n → (FactorAction.inn G).index ∣ 2 * f * Nat.gcd n (q-1)) :
    Outer G n f := by
  apply by_dvd hf (Nat.gcd_pos_of_pos_left (q-1) (by omega)) (Nat.gcd_le_left _ (by omega))
  rcases hn.eq_or_lt with eq|gt
  · rw [mul_assoc]
    exact (two eq.symm).trans (dvd_mul_left _ _)
  exact more gt

end BabaiDiameter.Orders
