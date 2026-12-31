import BabaiDiameter.LogLog.LocalDepthShort
import BabaiDiameter.Models.Window

/-! Local volume excludes long doubling chains, even for the enlarged alphabets. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window.Base
open Real Vtlean.NonVN
variable {G : Type} [Group G] {S A : Finset G} {k X : ℝ}
local notation "Q" => radiusScale k X

variable (reg : Regime k X)
include reg

theorem qone : 1 ≤ Q := by linarith only [reg.scale_large]

theorem count_bound : 4 * (countStep X : ℝ) ≤ Q := by
  have t := reg.dominates_fixed (by decide : 2 ≤ 10 ^ 20)
  linarith only [t, countStep_le reg.positive.le, reg.large,
    mul_le_mul_of_nonneg_right reg.large reg.positive.le]

theorem count_le : (⌈2 * X⌉₊ : ℝ) ≤ Q := by
  have le := count_bound reg
  rw [countStep, Nat.cast_succ] at le
  linarith only [le, Nat.cast_nonneg (α := ℝ) ⌈2 * X⌉₊]

theorem cone_radius : 2 * ((countStep X : ℝ) * (2 * Q ^ 1900)) ≤ Q ^ 1902 := by
  have qp := zero_lt_one.trans_le (qone reg)
  rw [show 2 * ((countStep X : ℝ) * (2 * Q ^ 1900)) =
    4 * (countStep X : ℝ) * Q ^ 1900 by ring]
  apply (mul_le_mul_of_nonneg_right (count_bound reg) (by positivity : 0 ≤ Q ^ 1900)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ (qone reg) (by decide)

theorem within_volume (vol : log ((ball S (Q ^ 3000)).card : ℝ) ≤ X) :
    LocalDepth.Small (wordBalls S) ⌈2 * X⌉₊ (Q ^ 2000) := by
  have qp := zero_lt_one.trans_le (qone reg)
  have len : (⌈2 * X⌉₊ : ℝ) * Q ^ 2000 ≤ Q ^ 3000 := by
    apply (mul_le_mul_of_nonneg_right (count_le reg) (by positivity : 0 ≤ Q ^ 2000)).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ (qone reg) (by decide)
  apply lt_of_le_of_lt (Finset.card_le_card ((wordBalls S).mono len))
  change (ball S (Q ^ 3000)).card < _
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_pow, Nat.cast_ofNat,
    ← log_lt_log_iff (Vtlean.NonVN.card_pos _ _) (by positivity), log_pow]
  apply vol.trans_lt
  have hi := mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) ⌈2 * X⌉₊)
  linarith only [hi, Nat.le_ceil (2 * X), reg.positive]

theorem short_letters (sub : A ⊆ ball S (Q ^ 1902)) : ball A (Q ^ 2) ⊆ ball S (Q ^ 1904) := by
  have qp := zero_lt_one.trans_le (qone reg)
  have w := (wordBalls S).words (by positivity : 0 ≤ Q ^ 1902) (sq_nonneg Q) sub
  rw [← pow_add] at w
  exact w

theorem short_inclusion (sub : A ⊆ ball S (Q ^ 1902)) :
    ball A (Q ^ 2) ⊆ ball S (Q ^ 2000) :=
  (short_letters reg sub).trans (ball_mono (pow_le_pow_right₀ (qone reg) (by decide)))

theorem short_closure (vol : log ((ball S (Q ^ 3000)).card : ℝ) ≤ X)
    (aa : Admissible A) (sub : A ⊆ ball S (Q ^ 1902)) {x : G} (hx : x ∈ ball A (Q ^ 2)) :
    stage A {x} ⌈2 * X⌉₊ = Subgroup.normalClosure ({x} : Set G) := by
  have qp := zero_lt_one.trans_le (qone reg)
  apply (within_volume reg vol).normal (by positivity) aa.generates
  rintro _ ⟨g, hg, y, hy, rfl⟩
  rw [Set.mem_singleton_iff.mp hy]
  have gsmall : g ∈ ball A (Q ^ 2) :=
    ball_mono ((count_le reg).trans (le_self_pow₀ (qone reg) (by decide))) hg
  have short := short_letters reg sub
  apply (wordBalls S).mono _ ((wordBalls S).conjugate (by positivity : 0 ≤ Q ^ 1904)
    (by positivity : 0 ≤ Q ^ 1904) (short gsmall) (short hx))
  rw [show 2 * Q ^ 1904 + Q ^ 1904 = 3 * Q ^ 1904 by ring]
  apply (mul_le_mul_of_nonneg_right (by linarith only [reg.scale_large] : 3 ≤ Q)
    (by positivity : 0 ≤ Q ^ 1904)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ (qone reg) (by decide)

end BabaiDiameter.LogLog.Window.Base
