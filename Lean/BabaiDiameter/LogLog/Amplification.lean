import BabaiDiameter.LogLog.AmplificationPower
import BabaiDiameter.LogLog.Chains

/-! Amplification within the error and dimension bounds for quotient models. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Real

namespace Amplification

theorem reciprocal {d c : ℝ} {n m : ℕ} (dp : 0 < d) (high : c ≤ d ^ n)
    (eq : m = n + n) : c * (1 / d ^ m) ≤ 1 / d ^ n := by
  rw [eq]
  have pos := pow_pos dp n
  apply (mul_le_mul_of_nonneg_right high (by positivity : 0 ≤ 1 / d ^ (n + n))).trans
  rw [pow_add, ← mul_div_assoc, mul_div_mul_left _ _ pos.ne']

theorem precision (s : Scales) :
    10 ^ 245 * (1 / (s.P : ℝ) ^ 20000) ≤ 1 / (s.P : ℝ) ^ 10000 := by
  have high : (10 : ℝ) ^ 245 ≤ (s.P : ℝ) ^ 10000 := by
    apply le_trans _ (pow_le_pow_right₀ s.P1 (by decide : 245 ≤ 10000))
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [s.P_large]) _
  exact reciprocal (d := (s.P : ℝ)) (c := (10 : ℝ) ^ 245) (n := 10000) (m := 20000)
    s.Pp high (by decide)

theorem dimension {s : Scales} {d d' : ℝ} (pos : 0 < d) (pos' : 0 < d')
    (hi : d ≤ (s.a.Y : ℝ) ^ 12) (le : log d' ≤ 10 ^ 245 * log d) :
    log (2 * d') ≤ 10 ^ 250 * s.W := by
  have rate := log_le_log pos hi
  rw [log_pow, s.logY, Nat.cast_ofNat] at rate
  have bound : s.W * log 2 ≤ s.W :=
    mul_le_of_le_one_right s.Wp.le (by linarith only [log_two_lt_d9])
  rw [log_mul (by norm_num) pos'.ne']
  linarith only [rate, le, bound, log_two_lt_d9, s.W_large]

end Amplification

theorem scaled_amplify {s : Scales} (_large : 10 ^ 600 ≤ s.q) {G I : Type}
    [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
    (V : BallSystem G) (M : G → Matrix I I ℂ)
    (lo : 2 ≤ Fintype.card I) (hi : (Fintype.card I : ℝ) ≤ (s.a.Y : ℝ) ^ 12)
    (h : LocalModel (V.sets ((s.P : ℝ) ^ 100000)) (1 / (s.P : ℝ) ^ 20000) M)
    (gap : Gap (V.sets ((s.P : ℝ) ^ 100000)) (1 / 10 ^ 244) M) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
      (N : G → Matrix J J ℂ), 2 ≤ Fintype.card J ∧
      Real.log (2 * (Fintype.card J : ℝ)) ≤ 10 ^ 250 * s.W ∧
      LocalModel (V.sets ((s.P : ℝ) ^ 100000)) (1 / (s.P : ℝ) ^ 10000) N ∧
      Gap (V.sets ((s.P : ℝ) ^ 100000)) (1 / 2) N := by
  obtain ⟨J, fj, dj, nj, N, card, dim, modelN, half, _, _⟩ := amplify h gap
  exact ⟨J, fj, dj, nj, N, lo.trans card,
    Amplification.dimension (by positivity) (by positivity) hi dim,
    modelN.restrict (Finset.Subset.refl _) modelN.one modelN.inv
      (Amplification.precision s), half⟩

end BabaiDiameter.LogLog
