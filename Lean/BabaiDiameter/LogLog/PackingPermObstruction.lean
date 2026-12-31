import BabaiDiameter.LogLog.PackingPermIteration

/-! Few moved points force too many heavy transitions for the iterated law. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Vtlean.NonVN Finset Real
open scoped Classical commutatorElement

namespace Permutations
variable {G I : Type} [Group G] [Fintype I] (p : G →* Equiv.Perm I)

omit [Fintype I] in
private theorem fixed_bound (ν : Law G) {α : ℝ} (ap : 0 < α) (i : I) :
    1 ≤ ν.pr (fun g => p g i ≠ i) + ν.pr (Hit.Hot ν (fun g => p g i) α) + α := by
  let f := fun g => p g i
  let H := Hit.Hot ν f α
  have cost : ν.pr (fun g => f g = i) ≤ ν.pr H + α := by
    apply le_trans _ (add_le_add le_rfl (Hit.not_hot ν f ap.le i))
    apply Law.pr_le_add
    intro g hg
    by_cases h : H g
    · exact .inl h
    · exact .inr ⟨h,hg⟩
  have e : ν.pr (fun g => p g i ≠ i) = 1 - ν.pr (fun g => f g = i) :=
    ν.pr_not (fun g => f g = i)
  rw [e]
  linarith only [cost]

set_option maxRecDepth 4096 in
private theorem fixed_total [DecidableEq I] (ν : Law G) {B : ℝ} (bp : 0 < B)
    {d : ℝ} (moved : ∀ g ∈ ν.support, ((univ.filter fun i => p g i ≠ i).card:ℝ) ≤ d) :
    (Fintype.card I:ℝ) ≤ d + heavy p B ν + (Fintype.card I:ℝ)/B^100 := by
  have count : (∑ i, ν.pr (fun g => p g i ≠ i)) ≤ d := by
    rw [← ν.ex_card_filter univ (fun i g => p g i ≠ i)]
    exact ν.ex_le_const_support moved
  have ap : 0 < 1/B^100 := by positivity
  have all := sum_le_sum (s := univ) (fun i _ => fixed_bound p ν ap i)
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,
    nsmul_eq_mul,mul_one,mul_one_div] at all
  exact all.trans (add_le_add (add_le_add count le_rfl) le_rfl)

private theorem rate {B n : ℝ} (bp : 10^30 ≤ B) (nn : 0 ≤ n)
    {k : ℕ} (hk : k ≠ 0) : n/B^k ≤ n/8 := by
  have b8 : 8 ≤ B := by linarith only [bp]
  exact div_le_div_of_nonneg_left nn (by norm_num) (b8.trans
    (le_self_pow₀ (by linarith only [b8]) hk))

private theorem heavy_bound {B n : ℝ} {t : ℕ} (bp : 10^30 ≤ B) (nn : 0 ≤ n)
    (dep : (2:ℝ)^t ≤ B) :
    ((2:ℝ)^(t+1)-1)*(n/B^6) ≤ n/4 := by
  have b0 : 0 < B := by linarith only [bp]
  calc
    _ ≤ 2*B*(n/B^6) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [pow_succ]
      linarith only [dep]
    _ = 2*(n/B^5) := by field_simp
    _ ≤ 2*(n/8) := mul_le_mul_of_nonneg_left (rate bp nn (by decide)) (by norm_num)
    _ = _ := by ring

theorem obstruction [DecidableEq I] [Nonempty I] {A : Finset G} {B : ℝ}
    (bp : 10^30 ≤ B) {t : ℕ} (dep : (2:ℝ)^t ≤ B)
    (rel : ∀ g ∈ ball A (B^2000001), g ∈ Layers.term (⊤ : Subgroup G) t →
      ((univ.filter fun i => p g i ≠ i).card:ℝ) ≤ (Fintype.card I:ℝ)/B^2000001)
    (μ : Law G) (sub : μ.support ⊆ ball A (B^4000))
    (start : heavy p B μ ≤ (Fintype.card I:ℝ)/B^6)
    (step : ∀ ν : Law G, heavy p B (advance μ ν) ≤
      2*heavy p B ν + (Fintype.card I:ℝ)/B^6) : False := by
  have bp' : 0 < B := by linarith only [bp]
  have pos : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have len := sequence_length bp dep
  have sparse (g : G) (hg : g ∈ (sequence μ t).support) :
      ((univ.filter fun i => p g i ≠ i).card:ℝ) ≤ (Fintype.card I:ℝ)/B^2000001 := by
    obtain ⟨lg,mem⟩ := sequence_support (by positivity) sub t g hg
    exact rel g (ball_mono len lg) mem
  have upper := (sequence_heavy p μ start step t).trans (heavy_bound bp pos.le dep)
  have lower := fixed_total p _ bp' sparse
  have dr := rate bp pos.le (by decide : (2000001:ℕ) ≠ 0)
  have diag := rate bp pos.le (by decide : (100:ℕ) ≠ 0)
  linarith only [lower,upper,dr,diag,pos]

end Permutations

end BabaiDiameter.LogLog.Packing
