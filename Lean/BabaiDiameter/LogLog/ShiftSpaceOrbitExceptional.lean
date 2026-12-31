import BabaiDiameter.LogLog.ShiftSpace
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Exceptional coordinates cannot have a surjective pair projection. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Orbit
open Finset
open scoped Classical

variable {G Ω : Type} [Group G] {p : ℕ}

theorem primitive {a : ℂ} (hp : p.Prime) (ha : a ^ p = 1) (ne : a ≠ 1) :
    IsPrimitiveRoot a p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← orderOf_eq_prime ha ne]
  exact IsPrimitiveRoot.orderOf _

variable {B : Ω → Type} [∀ i, CommGroup (B i)] (β : ∀ i, G →* B i)
  (χ : G →* ℂ) (g : G)

def Good (i : Ω) : Prop := ∃ u : G, β i u = 1 ∧ χ u = χ g

theorem one_good (hp : p.Prime) (law : ∀ v, χ v ^ p = 1) {i j : Ω}
    (pair : Function.Surjective (fun u : G => (β i u, β j u))) :
    Good β χ g i ∨ Good β χ g j := by
  obtain ⟨u, hu⟩ := pair (1, β j g)
  have hi : β i u = 1 := congrArg Prod.fst hu
  have hj : β j u = β j g := congrArg Prod.snd hu
  by_cases eq : χ u = 1
  · right
    refine ⟨u⁻¹ * g, by rw [map_mul, ← hj, map_inv, inv_mul_cancel], ?_⟩
    have t : χ u⁻¹ = 1 := by
      rw [← mul_one (χ u⁻¹), ← eq, ← map_mul, inv_mul_cancel, map_one]
      exact eq.symm
    rw [map_mul, t, one_mul]
  · left
    have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨k, _, e⟩ := (primitive hp (law u) eq).eq_pow_of_pow_eq_one (law g)
    exact ⟨u ^ k, by rw [map_pow, hi, one_pow], by rw [map_pow, e]⟩

theorem exceptions [Fintype Ω] (hp : p.Prime) (law : ∀ v, χ v ^ p = 1)
    (μ : Ω → ℝ) (nn : ∀ i, 0 ≤ μ i)
    (mass : ∀ i, ∑ j ∈ univ.filter
      (fun j => ¬ Function.Surjective (fun u : G => (β i u, β j u))), μ j ≤ 1 / 32) :
    ∃ bad : Finset Ω, (∑ i ∈ bad, μ i) ≤ 1 / 32 ∧ ∀ i, i ∉ bad → Good β χ g i := by
  let bad := univ.filter (fun i => ¬ Good β χ g i)
  have mem (i : Ω) : i ∈ bad ↔ ¬ Good β χ g i := by simp [bad]
  refine ⟨bad, ?_, fun i h => by_contra fun t => h ((mem i).mpr t)⟩
  by_cases h : bad.Nonempty
  · obtain ⟨i, hi⟩ := h
    apply le_trans _ (mass i)
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => nn j)
    intro j hj
    exact mem_filter.mpr ⟨mem_univ j, fun pair =>
      (one_good β χ g hp law pair).elim ((mem i).mp hi) ((mem j).mp hj)⟩
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
    norm_num

end BabaiDiameter.LogLog.Orbit
