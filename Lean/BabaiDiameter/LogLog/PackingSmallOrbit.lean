import BabaiDiameter.LogLog.DepthFinish

/-! A large coordinate group forces a positive chance of a nontrivial
permutation under a common walk. The estimate is stable under pullback. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Packing
open Real Subgroup Vtlean.NonVN
open scoped Classical

namespace SmallBlocks
open Finset

variable {G K : Type} [Group G] [Group K] {n : ℕ}

def Wide (p : G →* Equiv.Perm (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ 3 → ∀ b : Fin n, b ∉ S →
    100 ≤ Nat.card {y : Fin n // ∃ g, (∀ z ∈ S, p g z = z) ∧ p g b = y}

def OrbitBound : Prop :=
  ∀ {I : Type} [Fintype I] (K : Subgroup (Equiv.Perm I)),
    10^20*(Fintype.card I:ℝ) < log (Nat.card K) →
    ∃ n : ℕ, 100 ≤ n ∧ n ≤ Fintype.card I ∧ ∃ p : K →* Equiv.Perm (Fin n),
      (∀ i j, ∃ g, p g i = j) ∧ Wide p

def Tests (B : ℝ) (μ : Law G) : Prop :=
  ∀ n : ℕ, 100 ≤ n → (n:ℝ) ≤ B^3 → ∀ p : G →* Equiv.Perm (Fin n),
    (∀ i j, ∃ g, p g i = j) → Wide p → 1/B^5 ≤ μ.pr (fun g => p g ≠ 1)

def WalkBound : Prop :=
  ∀ {G : Type} [Group G] [Finite G] (X : Finset G) {B : ℝ}, 1000 ≤ B →
    (X.card:ℝ) ≤ B^100 → closure (X:Set G) = ⊤ →
    ∀ {t : ℕ}, (2:ℝ)^t ≤ B →
    ∃ μ : Law G, (∀ g ∈ μ.support, g ∈ ball X (B^500) ∧
      g ∈ Layers.term (⊤ : Subgroup G) t) ∧ Tests B μ

theorem Wide.pullback {p : K →* Equiv.Perm (Fin n)} (h : Wide p)
    (φ : G →* K) (onto : Function.Surjective φ) : Wide (p.comp φ) := by
  intro S size b nb
  apply (h S size b nb).trans
  let f : {y : Fin n // ∃ g, (∀ z ∈ S, p g z = z) ∧ p g b = y} →
      {y : Fin n // ∃ g, (∀ z ∈ S, (p.comp φ) g z = z) ∧ (p.comp φ) g b = y} :=
    fun y => ⟨y.val,by
      obtain ⟨g,fix,eq⟩ := y.property
      obtain ⟨x,rfl⟩ := onto g
      exact ⟨x,fix,eq⟩⟩
  apply Nat.card_le_card_of_injective f
  intro y z eq
  have same := congrArg Subtype.val eq
  exact Subtype.ext same

theorem detect (orbit : OrbitBound) {B : ℝ} {μ : Law G} (walk : Tests B μ)
    {m : ℕ} (small : (m:ℝ) ≤ B^3) (p : G →* Equiv.Perm (Fin m))
    (big : 10^20*(m:ℝ) < log (Nat.card p.range)) :
    1/B^5 ≤ μ.pr (fun g => p g ≠ 1) := by
  have h : 10^20*(Fintype.card (Fin m):ℝ) < log (Nat.card p.range) := by
    rwa [Fintype.card_fin]
  obtain ⟨n,lo,hi,q,trans,wide⟩ := orbit p.range h
  rw [Fintype.card_fin] at hi
  have onto := p.rangeRestrict_surjective
  have go (i j : Fin n) : ∃ g, (q.comp p.rangeRestrict) g i = j := by
    obtain ⟨x,hx⟩ := trans i j
    obtain ⟨g,rfl⟩ := onto x
    exact ⟨g,hx⟩
  apply (walk n lo ((Nat.cast_le.mpr hi).trans small) _ go
    (wide.pullback _ onto)).trans
  apply μ.pr_mono
  intro g nz eq
  have e : p.rangeRestrict g = 1 := Subtype.ext eq
  exact nz (by rw [MonoidHom.comp_apply,e,map_one])

theorem perm_bound {m : ℕ} {B : ℝ} (pos : 0 < m) (small : (m:ℝ) ≤ B^3) :
    log (Nat.card (Equiv.Perm (Fin m))) ≤ B^6 := by
  have le : (Fintype.card (Fin m):ℝ) ≤ B^3 := by rwa [Fintype.card_fin]
  have : Nonempty (Fin m) := ⟨⟨0,pos⟩⟩
  rw [show 6 = 3*2 from rfl,pow_mul]
  exact Depth.Comparison.permutation_size le

theorem pointwise (orbit : OrbitBound) {B : ℝ} (bp : 0 < B)
    {μ : Law G} (walk : Tests B μ)
    {m : ℕ} (pos : 0 < m) (small : (m:ℝ) ≤ B^3) (p : G →* Equiv.Perm (Fin m)) :
    log (Nat.card p.range) ≤ 10^20*(m:ℝ) + B^11 * μ.pr (fun g => p g ≠ 1) := by
  by_cases big : 10^20*(m:ℝ) < log (Nat.card p.range)
  · have bound : log (Nat.card p.range) ≤ B^6 :=
      (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
        (Nat.cast_le.mpr p.range.card_le_card_group)).trans (perm_bound pos small)
    have c : B^6 = B^11*(1/B^5) := by field_simp
    exact bound.trans (c.le.trans ((mul_le_mul_of_nonneg_left (detect orbit walk small p big)
      (by positivity : 0 ≤ B^11)).trans (le_add_of_nonneg_left (by positivity))))
  · exact (not_lt.mp big).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (μ.pr_nonneg _)))

end SmallBlocks
end BabaiDiameter.LogLog.Packing
