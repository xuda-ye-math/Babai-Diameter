import BabaiDiameter.LogLog.FrozenTests

/-! An increasing sequence of subgroups has a repeated value in the required window. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Frozen
open Real
variable {M : Type} [AddCommGroup M] [Finite M] {Z : ℕ}

theorem plateau (large : 10^10 ≤ Z) (size : log (Nat.card M) ≤ (Z:ℝ))
    {U : ℕ → AddSubgroup M} (mono : Monotone U) :
    ∃ m : ℕ, Z^190 ≤ m ∧ m ≤ 2*Z^190 ∧ U m = U (m+1) := by
  let L := Z^190
  have room : 2*Z ≤ L := by
    have zp : 0 < Z := by omega
    exact (show 2*Z ≤ Z^2 by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)).trans
      (Nat.pow_le_pow_right zp (by decide))
  by_contra! no
  have step (j : ℕ) (le : j ≤ 2*Z) : U (L+j) < U (L+j+1) := by
    apply lt_of_le_of_ne (mono (Nat.le_succ _))
    apply no
    · exact Nat.le_add_right _ _
    · change L+j ≤ 2*L
      omega
  let H (j : ℕ) := AddSubgroup.toSubgroup (U (L+j))
  have grow (j : ℕ) (le : j ≤ 2*Z+1) : (j:ℝ)/2 ≤ log (Nat.card (H j)) := by
    induction j with
    | zero =>
      rw [Nat.cast_zero,zero_div]
      exact log_nonneg (by exact_mod_cast (show 1 ≤ Nat.card (H 0) from Nat.card_pos))
    | succ j ih =>
      have lt : H j < H (j+1) := AddSubgroup.toSubgroup.strictMono (step j (by omega))
      rw [Nat.cast_succ]
      linarith only [ih (by omega),Layers.half lt]
  have limit (j : ℕ) : log (Nat.card (H j)) ≤ (Z:ℝ) := by
    apply le_trans _ size
    apply log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    exact Nat.cast_le.mpr (Subgroup.card_le_card_group _)
  have endpt := (grow _ le_rfl).trans (limit _)
  push_cast at endpt
  linarith only [endpt]

end BabaiDiameter.LogLog.Frozen
