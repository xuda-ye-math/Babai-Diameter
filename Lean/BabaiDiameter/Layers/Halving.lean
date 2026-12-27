import BabaiDiameter.Layers.Rotate

/-! Counting proper descents and turning a central series into a derived length bound. -/
set_option autoImplicit false
namespace BabaiDiameter.Layers
open Subgroup Real
open scoped commutatorElement
variable {G : Type*} [Group G]

open Vtlean.NonVN
variable [Finite G]

theorem half {H K : Subgroup G} (lt : H < K) :
    log (Nat.card H) + 1/2 ≤ log (Nat.card K) := by
  obtain ⟨d,hd⟩ := Subgroup.card_dvd_of_le lt.le
  have h := Subgroup.card_lt_of_lt lt
  have big : 2 ≤ d := by
    by_contra! no
    interval_cases d <;> simp_all
  have m : (Nat.card H:ℝ) * 2 ≤ Nat.card K := by
    exact_mod_cast (Nat.mul_le_mul_left _ big).trans_eq hd.symm
  have pos : 0 < (Nat.card H:ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have e := log_le_log (by positivity) m
  rw [log_mul pos.ne' (by norm_num)] at e
  linarith only [half_le_log_two,e]

theorem stop (F : ℕ → Subgroup G) (small : ∀ i, F i ≠ ⊥ → F (i+1) < F i)
    (closed : ∀ i, F i = ⊥ → F (i+1) = ⊥) {n : ℕ} (le : 2 * log (Nat.card G) ≤ n) :
    F n = ⊥ := by
  by_contra ne
  have step (i : ℕ) (nz : F i ≠ ⊥) : log (Nat.card (F i)) + i/2 ≤ log (Nat.card G) := by
    induction i with
    | zero =>
      rw [Nat.cast_zero,zero_div,add_zero]
      exact log_le_log (Nat.cast_pos.mpr Nat.card_pos)
        (Nat.cast_le.mpr (Subgroup.card_le_card_group _))
    | succ i ih =>
      have alive := mt (closed i) nz
      rw [Nat.cast_succ]
      linarith only [ih alive,half (small i alive)]
  have p := log_nonneg (show (1:ℝ) ≤ Nat.card (F (n+1)) by exact_mod_cast Nat.card_pos)
  linarith only [step n ne,le,p,half (small n ne)]


end BabaiDiameter.Layers
