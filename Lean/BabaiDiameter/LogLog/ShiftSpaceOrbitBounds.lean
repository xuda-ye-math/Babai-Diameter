import BabaiDiameter.LogLog.ShiftSpaceOrbitWords
import Mathlib.Data.Nat.Log

/-! The number of sampled words and the cost of retaining two coordinates. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Orbit
open ShiftSpace

variable {Z n p : ℕ}

theorem sample_size (large : 10 ^ 10 ≤ Z) (hp : p.Prime) (pn : p ≤ n) (nle : n ^ 100 ≤ Z) :
    ∃ l : ℕ, 2 * Z < p ^ l ∧ 2 * p ^ l ≤ Z ^ 2 := by
  have h : 1 < 2 * Z + 1 := by omega
  let l := Nat.clog p (2 * Z + 1)
  have pos : 0 < l := Nat.clog_pos hp.one_lt h
  have low : 2 * Z < p ^ l := Nat.le_pow_clog hp.one_lt _
  have high : p ^ l.pred ≤ 2 * Z := Nat.le_of_lt_succ (Nat.pow_pred_clog_lt_self p h)
  have le : 4 * p ≤ Z := calc
    4 * p ≤ p ^ 2 * p := Nat.mul_le_mul_right _
      ((by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left hp.two_le _))
    _ = p ^ 3 := (pow_succ _ _).symm
    _ ≤ p ^ 100 := Nat.pow_le_pow_right hp.pos (by decide)
    _ ≤ n ^ 100 := Nat.pow_le_pow_left pn _
    _ ≤ Z := nle
  refine ⟨l, low, ?_⟩
  calc
    2 * p ^ l = 2 * (p ^ l.pred * p) := by rw [← pow_succ, show l.pred + 1 = l from Nat.succ_pred_eq_of_pos pos]
    _ ≤ 2 * (2 * Z * p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ high)
    _ = 4 * p * Z := by ring
    _ ≤ Z ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ le

theorem pair_cost {i b : ℕ} (large : 10 ^ 10 ≤ Z) (hi : i ≤ 4 * Z)
    (nn : 1 < n) (nle : n ^ 100 ≤ Z) (bp : 0 < b) (ble : b ^ 100 ≤ Z) :
    i * (n * b) ≤ Z ^ 3 := by
  have n2 := (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 2 ≤ 100)).trans nle
  have b2 := (Nat.pow_le_pow_right bp (by decide : 2 ≤ 100)).trans ble
  have nb : n * b ≤ Z := by nlinarith [sq_nonneg ((n : ℤ) - b)]
  calc
    _ ≤ 4 * Z * Z := Nat.mul_le_mul hi nb
    _ ≤ Z * Z * Z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

theorem support_cost (large : 10 ^ 10 ≤ Z) : Z ^ 3 + Z ^ 3 ≤ Z ^ 5 := by
  rw [← two_mul, show 5 = 2 + 3 by rfl, pow_add]
  exact Nat.mul_le_mul_right _ ((by decide : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left (by omega) _))

variable {I B E : Type} [Fintype I] [DecidableEq I] [CommGroup B] [Finite B]
  [AddCommGroup E] [Module ℂ E]

theorem short_pair (large : 10 ^ 10 ≤ Z) (hi : Fintype.card I ≤ 4 * Z)
    (nn : 1 < n) (nle : n ^ 100 ≤ Z)
    (β : FreeGroup I →* B) (ble : Nat.card B ^ 100 ≤ Z)
    (R : FreeGroup I →* Module.End ℂ E) (comm : ∀ g k, Commute (R g) (R k))
    (law : ∀ g, R g ^ n = 1) (g : FreeGroup I) :
    ∃ u, len u ≤ Z ^ 3 ∧ R u = R g ∧ β u = β g := by
  let q := R.prod β
  have hc (u v : FreeGroup I) : Commute (q u) (q v) :=
    Prod.ext (comm u v).eq (mul_comm (β u) (β v))
  have hp (u : FreeGroup I) : q u ^ (n * Nat.card B) = 1 := by
    apply Prod.ext
    · change R u ^ (n * Nat.card B) = 1
      rw [pow_mul, law, one_pow]
    · change β u ^ (n * Nat.card B) = 1
      rw [Nat.mul_comm, pow_mul, pow_card_eq_one', one_pow]
  obtain ⟨u, hu, eq⟩ := compress q hc (Nat.mul_pos (by omega : 0 < n) Nat.card_pos) hp g
  exact ⟨u, hu.trans (pair_cost large hi nn nle Nat.card_pos ble),
    congrArg Prod.fst eq, congrArg Prod.snd eq⟩

end BabaiDiameter.LogLog.Orbit
