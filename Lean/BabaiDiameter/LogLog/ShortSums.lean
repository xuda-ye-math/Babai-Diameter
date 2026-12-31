import BabaiDiameter.LogLog.ShortSumsSpan
import BabaiDiameter.LogLog.ShortSumsError

/-! A Fourier criterion for a short signed sum in a finite abelian group. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Real Finset
variable {M : Type*} [AddCommGroup M] [Finite M]

namespace ShortSums

theorem walk_positive {S : Finset M} {X ρ : ℝ} {y : M}
    (large : 100 ≤ X) (size : log (Nat.card M) ≤ X) (pos : 0 < ρ) (small : ρ < 1 / 2)
    (count : (S.card : ℝ) ≤ 2 * X)
    (test : ∀ ψ : M →+ AddCircle (1 : ℝ), (∀ s ∈ S, ‖ψ s‖ ≤ ρ / (2 * X)) →
      ‖ψ y‖ < 1 / 8) :
    0 < walk S X ⌊X ^ 5 * ρ⁻¹ ^ 2⌋₊ y := by
  classical
  let := Fintype.ofFinite M
  let A := univ.erase (0 : AddChar M ℂ)
  have card : (A.card : ℝ) ≤ Nat.card M := by
    rw [Nat.card_eq_fintype_card, ← AddChar.card_eq]
    exact Nat.cast_le.mpr (card_le_univ A)
  have mass : (A.card : ℝ) * exp (-2 * X) < 1 := calc
    _ ≤ (Nat.card M : ℝ) * exp (-2 * X) :=
      mul_le_mul_of_nonneg_right card (exp_pos _).le
    _ = exp (log (Nat.card M) + -2 * X) := by
      rw [exp_add, exp_log (Nat.cast_pos.mpr Nat.card_pos)]
    _ < 1 := exp_lt_one_iff.mpr (by linarith)
  have le := sum_le_sum (s := A) (fun χ _ => term_bound χ large pos small count test)
  rw [sum_const, nsmul_eq_mul, mul_neg] at le
  have z : eigen S X (0 : AddChar M ℂ) = 1 := by simp [eigen]
  rw [walk, ← add_sum_erase _ _ (mem_univ (0 : AddChar M ℂ)), z, one_pow,
    AddChar.zero_apply, Complex.one_re, one_mul]
  exact (show 0 < 1 + -((A.card : ℝ) * exp (-2 * X)) by linarith).trans_le
    (add_le_add_right le 1)

end ShortSums

theorem short_sums {X ρ : ℝ} (large : 100 ≤ X) (size : log (Nat.card M) ≤ X)
    (B : Set M) (y : M) (pos : 0 < ρ) (small : ρ < 1 / 2)
    (test : ∀ ψ : M →+ AddCircle (1 : ℝ), (∀ b ∈ B, ‖ψ b‖ ≤ ρ) → ‖ψ y‖ < 1 / 8) :
    ∃ l : List M, (∀ x ∈ l, x ∈ B ∨ -x ∈ B) ∧ l.sum = y ∧
      (l.length : ℝ) ≤ X ^ 5 * ρ⁻¹ ^ 2 := by
  obtain ⟨S, sub, count, span⟩ := dissociated_span size B
  have xp : 0 < X := by linarith
  have local_test (ψ : M →+ AddCircle (1 : ℝ)) (h : ∀ s ∈ S, ‖ψ s‖ ≤ ρ / (2 * X)) :
      ‖ψ y‖ < 1 / 8 := by
    apply test
    intro b hb
    apply (ShortSums.signed_bound ψ h (span b hb)).trans
    apply (mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ ρ / (2 * X))).trans
    exact (mul_div_cancel₀ ρ (by positivity : 2 * X ≠ 0)).le
  have t := ShortSums.walk_positive large size pos small count local_test
  obtain ⟨l, hl, eq, le⟩ := ShortSums.support S X t.ne'
  exact ⟨l, fun x hx => (hl x hx).imp (fun a => sub a) (fun a => sub a), eq,
    (Nat.le_floor_iff (by positivity)).mp le⟩

end BabaiDiameter.LogLog
