import BabaiDiameter.LogLog.PackingSpreadEstimate

/-! A bounded decreasing potential gives a short product with small prediction loss. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Vtlean.NonVN Finset Real
open scoped Classical commutatorElement

namespace Spread

theorem budget {B n k l d U V : ℝ} (bp : 10^30 ≤ B) (nn : 0 ≤ n)
    (kn : 0 ≤ k) (cost : k ≤ 3*n/B^10) (size : l ≤ B)
    (up : 0 < U) (fit : B^9*U ≤ V) (drop : d ≤ n/V) :
    k*l+n/B^20+4*U*d ≤ n/B^8 := by
  have b8 : 8 ≤ B := by linarith only [bp]
  have b1 : 1 ≤ B := by linarith only [b8]
  have b0 := zero_lt_one.trans_le b1
  have small : k*l ≤ 3*(n/B^9) := by
    apply (mul_le_mul_of_nonneg_left size kn).trans
    apply (mul_le_mul_of_nonneg_right cost b0.le).trans_eq
    field_simp
  have price : n/B^20 ≤ n/B^9 :=
    div_le_div_of_nonneg_left nn (pow_pos b0 _) (pow_le_pow_right₀ b1 (by decide))
  have loss : 4*U*d ≤ 4*(n/B^9) := by
    have hi : d ≤ n/B^9/U := by
      rw [div_div]
      exact drop.trans (div_le_div_of_nonneg_left nn (by positivity)
        fit)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' up).mp hi) (by norm_num)
  have goal : 8*(n/B^9) ≤ n/B^8 := by
    apply (mul_le_mul_of_nonneg_right b8 (div_nonneg nn (by positivity))).trans_eq
    field_simp
  linarith only [small,price,loss,goal]

variable {G I : Type} [Group G] [Fintype I] [Nonempty I]
  (p : G →* Equiv.Perm I) (A : Finset G) (σ : Law (Finset I))

private theorem extend_words {μ ν : Law G} {r : ℝ} (rn : 0 ≤ r)
    (sub : μ.support ⊆ ball A r) (letters : ν.support ⊆ A) :
    (extend μ ν).support ⊆ ball A (r+1) := by
  intro g hg
  obtain ⟨y,hy,hg⟩ := Law.mem_support_bind.mp hg
  obtain ⟨x,hx,rfl⟩ := Law.mem_support_map.mp hg
  exact mem_ball_mul rn zero_le_one (sub hx) (subset_ball le_rfl (letters hy))

private theorem drop_at (ν : Law G) (letters : ν.support ⊆ A) {R D : ℝ}
    (pos : 0 < D) (high : D+1 ≤ R) :
    ∃ μ : Law G, μ.support ⊆ ball A R ∧
      power p μ σ - power p (extend μ ν) σ ≤ (Fintype.card I:ℝ)/D := by
  let n := (Fintype.card I:ℝ)
  let d := n/D
  have np : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  by_contra! bad
  have descend (k : ℕ) (hk : (k:ℝ) ≤ R) :
      ∃ μ : Law G, μ.support ⊆ ball A (k:ℝ) ∧ power p μ σ ≤ n-k*d := by
    induction k with
    | zero =>
      refine ⟨Law.pure 1,?_,?_⟩
      · simp only [Law.support_pure,singleton_subset_iff,one_ball]
      · rw [Nat.cast_zero,zero_mul,sub_zero]
        exact power_le _ _ _
    | succ k ih =>
      rw [Nat.cast_succ] at hk ⊢
      have h : (k:ℝ) ≤ R := by linarith only [hk]
      obtain ⟨μ,sub,le⟩ := ih h
      refine ⟨extend μ ν,extend_words A (Nat.cast_nonneg _) sub letters,?_⟩
      have down : d < power p μ σ-power p (extend μ ν) σ :=
        bad μ (sub.trans (ball_mono h))
      linarith only [down,le]
  obtain ⟨μ,_,h⟩ := descend ⌊R⌋₊ (Nat.floor_le (by linarith only [high,pos]))
  have large : D < (⌊R⌋₊:ℝ) := by
    linarith only [high,Nat.lt_floor_add_one (R)]
  have pd : 0 < d := div_pos np pos
  have too : n < (⌊R⌋₊:ℝ)*d :=
    (mul_div_cancel₀ n pos.ne').symm.trans_lt
      (mul_lt_mul_of_pos_right large pd)
  exact (power_nonneg p μ σ).not_gt (h.trans_lt (sub_neg.mpr too))

theorem plateau (ν : Law G) (letters : ν.support ⊆ A) {B : ℝ} (bp : 10^30 ≤ B) :
    ∃ μ : Law G, μ.support ⊆ ball A (B^4000) ∧
      power p μ σ - power p (extend μ ν) σ ≤ (Fintype.card I:ℝ)/B^3999 := by
  have b1 : 1 ≤ B := by linarith only [bp]
  have b0 := zero_lt_one.trans_le b1
  have high : B^3999+1 ≤ B^4000 := by
    rw [pow_succ B 3999]
    linarith only [one_le_pow₀ b1 (n := 3999),
      mul_le_mul_of_nonneg_left bp (pow_nonneg b0.le 3999)]
  exact drop_at p A σ ν letters (D := B^3999) (by positivity) high

end Spread

end BabaiDiameter.LogLog.Packing
