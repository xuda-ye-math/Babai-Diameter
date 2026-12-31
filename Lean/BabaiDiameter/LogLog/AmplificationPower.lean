import BabaiDiameter.LogLog.AmplificationGap
import BabaiDiameter.LogLog.AmplificationTensor

/-! An explicit number of tensor factors for a trace deficit of one half. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Matrix Real

namespace Amplification

theorem decay {δ : ℝ} {n : ℕ} (rate : δ ≤ 1) (high : 1 ≤ (n : ℝ) * δ) :
    (1 - δ) ^ n ≤ 1 - 1 / 2 := by
  apply (pow_le_pow_left₀ (sub_nonneg.mpr rate) (one_sub_le_exp_neg δ) n).trans
  rw [← exp_nat_mul, mul_neg, exp_neg]
  have le : 2 ≤ exp ((n : ℝ) * δ) := by linarith only [high, add_one_le_exp ((n : ℝ) * δ)]
  rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith only [le]

theorem bound {a d : ℝ} {δ : ℝ} {n : ℕ} (nn : 0 ≤ a) (dn : 0 ≤ d)
    (rate : δ ≤ 1) (high : 1 ≤ (n : ℝ) * δ) (gap : a ≤ (1 - δ) * d) :
    a ^ n ≤ (1 - 1 / 2) * d ^ n := by
  apply (pow_le_pow_left₀ nn gap n).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (decay rate high) (pow_nonneg dn n)

theorem repeated {G I : Type} [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
    {Ω : Finset G} {ε : ℝ} {M : G → Matrix I I ℂ} (localM : LocalModel Ω ε M)
    {δ : ℝ} (gap : Gap Ω δ M) (rate : δ ≤ 1) {n : ℕ} (np : 1 ≤ n) (high : 1 ≤ (n : ℝ) * δ) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
      (N : G → Matrix J J ℂ), Fintype.card I ≤ Fintype.card J ∧
      Real.log (Fintype.card J) ≤ (n : ℝ) * Real.log (Fintype.card I) ∧
      LocalModel Ω ((n : ℝ) * ε) N ∧ Gap Ω (1 / 2) N ∧ Separated Ω 1 N ∧
      ∀ g ∈ Ω, g ≠ 1 → (Fintype.card J : ℝ) ≤ (N g - 1).frobeniusNorm ^ 2 := by
  obtain ⟨J, fj, dj, nj, N, card, localN, tr⟩ := tensor_power localM n np
  have half : Gap Ω (1 / 2) N := by
    intro g hg ne
    rw [card, Nat.cast_pow, tr, norm_pow]
    exact bound (norm_nonneg _) (Nat.cast_nonneg _) rate high (gap g hg ne)
  refine ⟨J, fj, dj, nj, N, ?_, ?_, localN, half, gap_half localN half⟩
  · rw [card]
    exact Nat.le_self_pow (by omega) _
  · rw [card, Nat.cast_pow, log_pow]

end Amplification

theorem amplify {G I : Type} [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
    {Ω : Finset G} {ε : ℝ} {M : G → Matrix I I ℂ} (localM : LocalModel Ω ε M)
    (gap : Gap Ω (1 / 10 ^ 244) M) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
      (N : G → Matrix J J ℂ), Fintype.card I ≤ Fintype.card J ∧
      Real.log (Fintype.card J) ≤ 10 ^ 245 * Real.log (Fintype.card I) ∧
      LocalModel Ω (10 ^ 245 * ε) N ∧ Gap Ω (1 / 2) N ∧ Separated Ω 1 N ∧
      ∀ g ∈ Ω, g ≠ 1 → (Fintype.card J : ℝ) ≤ (N g - 1).frobeniusNorm ^ 2 := by
  have high : 1 ≤ ((10 ^ 245 : ℕ) : ℝ) * (1 / 10 ^ 244 : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    norm_num
  have out := Amplification.repeated localM gap (by norm_num)
    (one_le_pow₀ (by norm_num) : 1 ≤ (10 ^ 245 : ℕ)) high
  rw [Nat.cast_pow, Nat.cast_ofNat] at out
  exact out

end BabaiDiameter.LogLog
