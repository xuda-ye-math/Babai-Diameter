import BabaiDiameter.Expenses.Sum
import BabaiDiameter.Expenses.Degree

/-! Charging the logarithmic order and the factorial cost to the same factor count. -/
set_option autoImplicit false
namespace BabaiDiameter.Expenses
open Subgroup Real
variable {G H ι : Type*} [Group G] [Group H] {n m d : ℕ}
  {T : ι → Type*} [∀ i, Group (T i)] {f : G →* (∀ i, T i)}
  {F : BallSystem G} {s Y X k b C : ℝ}
open Finset Packing
variable {t U R D : ℝ}

variable [Fintype ι] [∀ i, Finite (T i)] {a : ι → ℕ}

theorem charge (p : ∀ i, Packet (T i) (a i)) (cc : 1 ≤ C)
    (other : ∀ i, ¬ IsAlternatingCopy (T i) → log (Nat.card (T i)) ≤ C*t^2)
    (sum : (Fintype.card ι:ℝ) + ∑ i, (a i:ℝ) ≤ R)
    (high : log (10*R+1) ≤ 10^6*t^2) :
    log (Nat.card (∀ i, T i)) + log (Nat.factorial (Nat.card ι)) ≤ 10^8*C*(R*t^2) := by
  have aa : 0 ≤ ∑ i, (a i:ℝ) := by positivity
  have u : 0 ≤ (Fintype.card ι:ℝ) := Nat.cast_nonneg _
  have v : (Fintype.card ι:ℝ) ≤ R := by linarith only [sum,aa]
  have w : ∑ i, (a i:ℝ) ≤ R := by linarith only [sum,u]
  have cn : 0 ≤ C := zero_le_one.trans cc
  have k := log_order p (mul_nonneg cn (sq_nonneg _)) other w
  rw [Nat.card_eq_fintype_card (α:=ι)]
  have m := (factorial (Fintype.card ι)).trans (mul_le_mul_of_nonneg_left
    ((log_le_log (by positivity) (by linarith only [u,v])).trans high) u)
  have r : 0 ≤ R := u.trans v
  linarith only [k,m,mul_le_mul_of_nonneg_left high aa,
    mul_le_mul_of_nonneg_right cc (mul_nonneg r (sq_nonneg t)),
    mul_le_mul_of_nonneg_right v (mul_nonneg cn (sq_nonneg t)),
    mul_le_mul_of_nonneg_right v (sq_nonneg t),mul_le_mul_of_nonneg_right w (sq_nonneg t),
    mul_nonneg r (sq_nonneg t)]

end BabaiDiameter.Expenses
