import BabaiDiameter.LogLog.WindowBaseScale

/-! Greedy covering by letters of the original generating set, using only local volume. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window.Base
open Real Vtlean.NonVN Finset
variable {G : Type} [Group G] {S : Finset G} {X k : ℝ}
local notation "Q" => radiusScale k X

theorem sparse (xp : 0 < X) (cap : (ball S (⌈2 * X⌉₊ : ℝ)).card < 2 ^ ⌈2 * X⌉₊) :
    ∃ A : Finset G, A ⊆ S ∧ (A.card : ℝ) ≤ 2 * X ∧ S ⊆ ball A (4 * X) := by
  classical
  let P := fun n : ℕ => ∃ A : Finset G, A ⊆ S ∧ A.card ≤ n ∧ 2 ^ n ≤ (ball A n).card
  let L := ⌈2 * X⌉₊
  let n := Nat.findGreatest P L
  have init : P 0 := ⟨∅, empty_subset S, le_rfl,
    by rw [pow_zero]; exact Finset.card_pos.mpr ⟨1, one_ball _ _⟩⟩
  obtain ⟨A, sub, small, large⟩ := (Nat.findGreatest_spec (Nat.zero_le L) init : P n)
  have lt : n < L := by
    apply lt_of_le_of_ne (Nat.findGreatest_le _)
    intro eq
    have bound := large.trans (card_le_card (ball_mono_set sub))
    rw [eq] at bound
    exact cap.not_ge bound
  have len : (n : ℝ) ≤ 2 * X := by
    have p : (n : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast lt
    have q : (L : ℝ) < 2 * X + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  refine ⟨A, sub, (Nat.cast_le.mpr small).trans len, ?_⟩
  intro x hx
  apply ball_mono (by linarith : (n : ℝ) + n ≤ 4 * X)
  by_contra far
  have step := doubling_step (Nat.cast_nonneg (α := ℝ) n) (subset_insert x A)
    (mem_insert_self _ _) far
  have more : P (n + 1) := by
    refine ⟨insert x A, insert_subset hx sub,
      (card_insert_le _ _).trans (Nat.succ_le_succ small), ?_⟩
    rw [pow_succ', Nat.cast_succ]
    exact (Nat.mul_le_mul_left 2 large).trans step
  exact (Nat.lt_irrefl n) (Nat.le_findGreatest lt more)

theorem alphabet_initial (reg : Regime k X) (adm : Admissible S)
    (vol : log ((ball S (Q ^ 3000)).card : ℝ) ≤ X) :
    ∃ A : Finset G, A ⊆ S ∧ Admissible A ∧ (A.card : ℝ) ≤ 10 * X ∧
      S ⊆ ball A (⌈4 * X⌉₊ : ℝ) := by
  have cap := (within_volume reg vol).mono (one_le_pow₀ (qone reg))
  rw [LocalDepth.Small, mul_one] at cap
  obtain ⟨B, sub, size, cover⟩ := sparse reg.positive cap
  have covered : S ⊆ ball (alphabet B) (⌈4 * X⌉₊ : ℝ) :=
    cover.trans ((ball_mono_set (show B ⊆ alphabet B from fun _ h => letters h)).trans
      (ball_mono (Nat.le_ceil _)))
  refine ⟨alphabet B, alphabet_subset adm.unit adm.inv sub,
    ⟨one_alphabet _, fun _ h => inv_alphabet.mpr h,
      closure_of_cover (Nat.cast_nonneg _) covered adm.generates⟩, ?_, covered⟩
  have upper : ((alphabet B).card : ℝ) ≤ 1 + 2 * (B.card : ℝ) := by exact_mod_cast alphabet_card B
  linarith only [upper, size, reg.xpos]

end BabaiDiameter.LogLog.Window.Base
