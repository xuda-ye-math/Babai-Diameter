import BabaiDiameter.LogLog.ShortSumsWalk
import BabaiDiameter.LogLog.ShortSumsCircle

/-! A large phase on one generator damps the character below the inverse group order. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.ShortSums
open Real Finset

theorem damping {X ρ a : ℝ} (large : 100 ≤ X) (pos : 0 < ρ) (small : ρ < 1 / 2)
    (nn : 0 ≤ a) (gap : a ≤ 1 - 8 * (ρ / (2 * X)) ^ 2 / (4 * X)) :
    a ^ ⌊X ^ 5 * ρ⁻¹ ^ 2⌋₊ ≤ exp (-2 * X) := by
  have xp : 0 < X := by linarith
  let d := 8 * (ρ / (2 * X)) ^ 2 / (4 * X)
  let K := X ^ 5 * ρ⁻¹ ^ 2
  have high : 2 ≤ K := calc
    (2 : ℝ) ≤ 100 ^ 5 := by norm_num
    _ ≤ X ^ 5 := pow_le_pow_left₀ (by norm_num) large _
    _ ≤ K := le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ ((one_le_inv₀ pos).mpr (by linarith)))
  have k : K / 2 ≤ (⌊K⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one K]
  have cost : 2 * X ≤ (⌊K⌋₊ : ℝ) * d := calc
    2 * X ≤ X ^ 2 / 4 := by nlinarith
    _ = K / 2 * d := by
      unfold K d
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right k (by unfold d; positivity)
  have e : a ≤ exp (-d) :=
    gap.trans ((by unfold d; linarith : 1 - d ≤ -d + 1).trans (add_one_le_exp _))
  apply (pow_le_pow_left₀ nn e _).trans
  rw [← exp_nat_mul, exp_le_exp]
  change (⌊K⌋₊ : ℝ) * -d ≤ _
  linarith

variable {M : Type*} [AddCommGroup M] [Finite M] {S : Finset M} {X ρ : ℝ}
  (χ : AddChar M ℂ)

theorem re_lower (s : M) : -1 ≤ (χ s).re := by
  have h := Complex.abs_re_le_norm (χ s)
  rw [AddChar.norm_apply] at h
  exact (abs_le.mp h).1

theorem eigen_nonneg (xp : 0 < X) (count : (S.card : ℝ) ≤ 2 * X) : 0 ≤ eigen S X χ := by
  have le := sum_le_card_nsmul S (fun s => 1 - (χ s).re) 2
    (fun s _ => by linarith [re_lower χ s])
  rw [nsmul_eq_mul] at le
  unfold eigen
  exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))

theorem term_bound {y : M} (large : 100 ≤ X) (pos : 0 < ρ) (small : ρ < 1 / 2)
    (count : (S.card : ℝ) ≤ 2 * X)
    (test : ∀ ψ : M →+ AddCircle (1 : ℝ), (∀ s ∈ S, ‖ψ s‖ ≤ ρ / (2 * X)) →
      ‖ψ y‖ < 1 / 8) :
    -exp (-2 * X) ≤ eigen S X χ ^ ⌊X ^ 5 * ρ⁻¹ ^ 2⌋₊ * (χ y).re := by
  have xp : 0 < X := by linarith
  have nn := eigen_nonneg χ xp count
  obtain ⟨ψ, phase_eq⟩ := phase χ
  by_cases good : ∀ s ∈ S, ‖ψ s‖ ≤ ρ / (2 * X)
  · rw [phase_eq]
    exact (neg_nonpos.mpr (exp_pos _).le).trans
      (mul_nonneg (pow_nonneg nn _) (cos_positive (test ψ good)))
  push Not at good
  obtain ⟨s, hs, bad⟩ := good
  have at_s : 8 * (ρ / (2 * X)) ^ 2 ≤ 1 - (χ s).re := by
    rw [phase_eq]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) bad.le 2)
      (by norm_num)).trans (cos_gap _)
  have t : 1 - (χ s).re ≤ ∑ i ∈ S, (1 - (χ i).re) := by
    apply single_le_sum _ hs
    intro i _
    exact sub_nonneg.mpr ((Complex.re_le_norm _).trans (χ.norm_apply i).le)
  have e := damping large pos small nn
    (sub_le_sub_left (div_le_div_of_nonneg_right (at_s.trans t) (by positivity)) 1)
  have r := mul_le_mul_of_nonneg_left (re_lower χ y)
    (pow_nonneg nn ⌊X ^ 5 * ρ⁻¹ ^ 2⌋₊)
  linarith only [e, r]

end BabaiDiameter.LogLog.ShortSums
