import BabaiDiameter.LogLog.ShiftSpaceBlocksPowers

/-! A product of signed conjugates has controlled length and additive approximation error. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.BlockShift
open Matrix Blocks Diagonal Finset

variable {I J G M : Type} [Group G] [Fintype I] [DecidableEq I] [AddCommGroup M]
  {s Y : ℝ} {V : BallSystem G} {A : G → Matrix I I ℂ} {e : I → J}
  {ι : M → G} {n : ℕ} {x : G}

theorem within_three (h : Chart V s Y A) (short : (n : ℝ) ≤ Y)
    (len : x ∈ V.sets (n * (s * Y ^ 2))) : Within V s Y 3 x := by
  apply V.mono _ len
  rw [mul_left_comm, pow_succ' Y 2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right short (by positivity)) h.start

theorem accumulate (h : Chart V s Y A) (zero : ι 0 = 1) (add : ∀ u v, ι (u + v) = ι u * ι v)
    (m : ℕ → M) (w : ℕ → J → Phase) (short : (n : ℝ) ≤ Y)
    (steps : ∀ j < n, Within V s Y 2 (ι (m j)) ∧
      (A (ι (m j)) - diag e (w j)).opNorm ≤ tiny Y 80) :
    ι (∑ j ∈ range n, m j) ∈ V.sets (n * (s * Y ^ 2)) ∧
      (A (ι (∑ j ∈ range n, m j)) - diag e (∑ j ∈ range n, w j)).opNorm ≤ n * tiny Y 79 := by
  induction n with
  | zero =>
    rw [range_zero, sum_empty, sum_empty, zero, h.model.identity, diag_zero, sub_self, opNorm_zero,
      Nat.cast_zero, zero_mul, zero_mul]
    exact ⟨V.one le_rfl, le_rfl⟩
  | succ n ih =>
    have le : (n : ℝ) ≤ Y := (Nat.cast_le.mpr (Nat.le_succ n)).trans short
    obtain ⟨len, near⟩ := ih le (fun j hj => steps j (Nat.lt_succ_of_lt hj))
    obtain ⟨len', near'⟩ := steps n (Nat.lt_succ_self _)
    rw [sum_range_succ, sum_range_succ, add, Nat.cast_succ, add_mul, one_mul, add_mul _ _ (tiny Y 79),
      one_mul]
    refine ⟨V.mul (mul_nonneg (Nat.cast_nonneg _) (h.nn _)) (h.nn _) len len', ?_⟩
    apply (mul h (within_three h le len) len' (by decide) (by decide) near near').trans
    rw [add_left_comm]
    exact add_le_add le_rfl (Diagonal.budget h.one h.two (tiny_le h.one (by decide)) le_rfl)

theorem detect (h : Chart V s Y A) (zero : ι 0 = 1) (add : ∀ u v, ι (u + v) = ι u * ι v)
    (inj : Function.Injective ι) (m : ℕ → M) (w : ℕ → J → Phase) (short : (n : ℝ) ≤ Y)
    (steps : ∀ j < n, Within V s Y 2 (ι (m j)) ∧
      (A (ι (m j)) - diag e (w j)).opNorm ≤ tiny Y 80)
    (cancel : ∑ j ∈ range n, w j = 0) : ∑ j ∈ range n, m j = 0 := by
  obtain ⟨len, near⟩ := accumulate h zero add m w short steps
  rw [cancel, diag_zero] at near
  have high := near.trans ((absorb h.one short (by decide : 1 < 79)).trans
    ((tiny_one h.one (by decide)).trans (one_div_le_one_div_of_le (by norm_num) h.large)))
  apply inj
  rw [zero]
  by_contra ne
  have low := h.sep _ (h.mono (within_three h short len) (by decide)) ne 1 norm_one
  rw [one_smul] at low
  linarith only [low, high]

end BabaiDiameter.LogLog.BlockShift
