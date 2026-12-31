import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A maximal dissociated subset gives signed generators with no repetitions. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Real Finset
variable {M : Type*} [AddCommGroup M] [Finite M]

theorem dissociated_span {X : ℝ} (size : log (Nat.card M) ≤ X) (B : Set M) :
    ∃ S : Finset M, (S : Set M) ⊆ B ∧ (S.card : ℝ) ≤ 2 * X ∧
      ∀ b ∈ B, ∃ c : M → ℤ, (∀ s ∈ S, |c s| ≤ 1) ∧ ∑ s ∈ S, c s • s = b := by
  classical
  let := Fintype.ofFinite M
  have count (S : Finset M) (_ : S ⊆ B.toFinset) (h : AddDissociated (S : Set M)) :
      S.card ≤ ⌊2 * X⌋₊ := by
    have le : 2 ^ S.card ≤ Nat.card M := by
      rw [← card_powerset, Nat.card_eq_fintype_card, ← card_univ]
      apply card_le_card_of_injOn (fun t : Finset M => ∑ s ∈ t, s) (fun _ _ => mem_univ _)
      exact fun _ ht _ hu => h (coe_subset.mpr (mem_powerset.mp ht))
        (coe_subset.mpr (mem_powerset.mp hu))
    have t := (log_le_log (by positivity) (Nat.cast_le.mpr le)).trans size
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow] at t
    have half : 1 / 2 ≤ log 2 := by
      linarith [one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Nat.le_floor
    linarith [mul_le_mul_of_nonneg_left half (Nat.cast_nonneg S.card)]
  obtain ⟨S, sub, card, span⟩ := exists_subset_addSpan_card_le_of_forall_addDissociated count
  have nn : 0 ≤ X :=
    (log_nonneg (Nat.one_le_cast.mpr (Nat.card_pos : 1 ≤ Nat.card M))).trans size
  refine ⟨S, fun _ h => Set.mem_toFinset.mp (sub h),
    (Nat.le_floor_iff (by positivity)).mp card, ?_⟩
  intro b hb
  obtain ⟨c, hc, eq⟩ := mem_addSpan.mp (span (Set.mem_toFinset.mpr hb))
  refine ⟨c, fun s _ => ?_, eq⟩
  rcases hc s with h | h | h <;> simp [h]

end BabaiDiameter.LogLog
