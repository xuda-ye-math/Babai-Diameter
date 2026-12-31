import BabaiDiameter.Walk.Costs

/-! Replacing new letters by the identity preserves the geometric upper bound. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window.Prefix
open Finset Vtlean.NonVN

theorem extend_average {α : Type} {A T : Finset α} (ha : A.Nonempty) (ht : T.Nonempty)
    (sub : A ⊆ T) {f : α → ℝ} {c : ℝ} (old : (unifOn A ha).ex f ≤ c)
    (extra : ∀ s ∈ T, s ∉ A → f s ≤ c) : (unifOn T ht).ex f ≤ c := by
  have cmp := sum_le_sum_of_subset_of_nonneg (f := fun s => c - f s) sub
    (fun s hs h => sub_nonneg.mpr (extra s hs h))
  rw [ex_unifOn, div_le_iff₀' (Nat.cast_pos.mpr (card_pos.mpr ha))] at old
  rw [ex_unifOn, div_le_iff₀' (Nat.cast_pos.mpr (card_pos.mpr ht))]
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at cmp
  linarith only [cmp, old]

variable {G : Type} [Group G] [DecidableEq G] {A T : Finset G} {a : ℝ}

def skip (A : Finset G) (s : G) : G := if s ∈ A then s else 1

variable [Fintype G]

theorem subinvariant (ha : 1 < a) (old : A.Nonempty) (new : T.Nonempty)
    (sub : A ⊆ T) (u : G → ℝ) (nn : ∀ g, 0 ≤ u g) :
    let μ := geometric (unifOn A old) ha
    μ.ex (fun g => survival a * (unifOn T new).ex (fun s => u (g * skip A s))) ≤ μ.ex u := by
  intro μ
  let f := fun s => survival a * μ.ex (fun g => u (g * skip A s))
  have bound : (unifOn A old).ex f ≤ μ.ex u := by
    have eq : (unifOn A old).ex f = survival a * (convolve μ (unifOn A old)).ex u := by
      rw [ex_convolve_right, ← Law.ex_const_mul]
      apply Law.ex_congr_support
      intro s hs
      rw [support_unifOn] at hs
      simp only [f, skip, ite_eq_left hs]
    rw [eq]
    have t : 0 ≤ 1 / a * u 1 := mul_nonneg (one_div_nonneg.mpr (zero_le_one.trans ha.le)) (nn _)
    exact (le_add_of_nonneg_left t).trans_eq (geometric_renewal_right _ ha u).symm
  have extra (s : G) (_ : s ∈ T) (h : s ∉ A) : f s ≤ μ.ex u := by
    simp only [f, skip, ite_eq_right h, mul_one]
    exact mul_le_of_le_one_left (μ.ex_nonneg u nn) (survival_lt ha).le
  rw [Law.ex_const_mul, μ.ex_comm (unifOn T new) (fun g s => u (g * skip A s)),
    ← Law.ex_const_mul]
  exact extend_average old new sub bound extra

omit [DecidableEq G] in
theorem start (σ : Law G) (ha : 1 < a) (u : G → ℝ) (nn : ∀ g, 0 ≤ u g) :
    u 1 ≤ a * (geometric σ ha).ex u := by
  have pa : 0 < a := zero_lt_one.trans ha
  rw [← div_le_iff₀' pa, div_eq_mul_one_div, mul_comm]
  exact (mul_le_mul_of_nonneg_right (geometric_origin σ ha) (nn _)).trans
    ((geometric σ ha).mass_mul_le_ex nn _)

end BabaiDiameter.LogLog.Window.Prefix
