import BabaiDiameter.LogLog.FrozenMean

/-! There is a stable pair of radii just below any feasible endpoint. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Frozen
open Real

variable {L : Type} [Group L] [Finite L] {Z b r k : ℕ}

theorem stable_radius (large : 10^10 ≤ Z) (size : log (Nat.card L) ≤ 2*(Z:ℝ))
    {F : ℕ → Subgroup L} (mono : Monotone F) (room : 20*Z ≤ b) :
    ∃ r : ℕ, b ≤ r + 20*Z ∧ r+4 ≤ b ∧ F r = F (r+4) := by
  by_contra! no
  let q (j : ℕ) := b - 20*Z + 4*j
  have step (j : ℕ) (lt : j < 5*Z) : F (q j) < F (q (j+1)) := by
    have e : q (j+1) = q j + 4 := by unfold q; omega
    rw [e]
    refine lt_of_le_of_ne (mono (by omega)) (no _ ?_ ?_) <;> unfold q <;> omega
  have grow (j : ℕ) (le : j ≤ 5*Z) : (j:ℝ)/2 ≤ log (Nat.card (F (q j))) := by
    induction j with
    | zero =>
      rw [Nat.cast_zero,zero_div]
      exact log_nonneg (by exact_mod_cast (show 1 ≤ Nat.card (F (q 0)) from Nat.card_pos))
    | succ j ih =>
      rw [Nat.cast_succ]
      linarith only [ih (by omega),Layers.half (step j le)]
  have lim := (grow _ le_rfl).trans
    ((log_le_log (Nat.cast_pos.mpr Nat.card_pos)
      (Nat.cast_le.mpr (Subgroup.card_le_card_group _))).trans size)
  push_cast at lim
  have zp : (0:ℝ) < Z := Nat.cast_pos.mpr (by omega)
  linarith only [lim,zp]

theorem radius_room (large : 10^10 ≤ Z) (count : k ≤ Z)
    (budget : Z^16 ≤ r + (k+1)*(20*Z)) : Z^15 < r ∧ 20*Z ≤ r := by
  have zp : 0 < Z := by omega
  have low : 42 * Z^15 ≤ Z^16 := by
    rw [pow_succ' Z 15]
    exact Nat.mul_le_mul_right _ (by omega)
  have cost : (k+1)*(20*Z) ≤ 40*Z^15 := by
    calc
      _ ≤ (2*Z)*(20*Z) := Nat.mul_le_mul_right _ (by omega)
      _ = 40*Z^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right zp (by decide))
  have big : 20*Z ≤ Z^15 := calc
    _ ≤ Z^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := Nat.pow_le_pow_right zp (by decide)
  omega

end BabaiDiameter.LogLog.Frozen
