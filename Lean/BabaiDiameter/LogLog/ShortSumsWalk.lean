import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! Fourier recursion for a lazy walk on a finite abelian group. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.ShortSums
open Finset
variable {M : Type*} [AddCommGroup M] [Finite M]
  (S : Finset M) (X : ℝ)

/-- Each signed letter has weight `1 / (8 * X)`. The remaining mass stays at zero. -/
noncomputable def eigen (χ : AddChar M ℂ) : ℝ :=
  1 - (∑ s ∈ S, (1 - (χ s).re)) / (4 * X)

noncomputable def walk (k : ℕ) (y : M) : ℝ :=
  ∑ χ : AddChar M ℂ, eigen S X χ ^ k * (χ y).re

theorem step (χ : AddChar M ℂ) (k : ℕ) (y : M) :
    eigen S X χ ^ (k + 1) * (χ y).re =
      eigen S X χ ^ k * (χ y).re -
      (∑ s ∈ S, (eigen S X χ ^ k * (χ y).re -
        (eigen S X χ ^ k * (χ (y + s)).re + eigen S X χ ^ k * (χ (y - s)).re) / 2)) /
        (4 * X) := by
  have t (s : M) :
      eigen S X χ ^ k * (χ y).re -
        (eigen S X χ ^ k * (χ (y + s)).re + eigen S X χ ^ k * (χ (y - s)).re) / 2 =
      eigen S X χ ^ k * (χ y).re * (1 - (χ s).re) := by
    rw [sub_eq_add_neg y, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_conj, Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [t]
  rw [← mul_sum, pow_succ]
  unfold eigen
  ring

theorem recursion (k : ℕ) (y : M) :
    walk S X (k + 1) y = walk S X k y -
      (∑ s ∈ S, (walk S X k y - (walk S X k (y + s) + walk S X k (y - s)) / 2)) /
      (4 * X) := by
  unfold walk
  simp_rw [step]
  rw [sum_sub_distrib, ← sum_div, sum_comm]
  simp_rw [sum_sub_distrib, ← sum_div, sum_add_distrib]

theorem support {k : ℕ} {y : M} (h : walk S X k y ≠ 0) :
    ∃ l : List M, (∀ x ∈ l, x ∈ S ∨ -x ∈ S) ∧ l.sum = y ∧ l.length ≤ k := by
  induction k generalizing y with
  | zero =>
    have z : y = 0 := by
      by_contra hy
      apply h
      simp only [walk, pow_zero, one_mul, ← Complex.re_sum,
        AddChar.sum_apply_eq_zero_iff_ne_zero.mpr hy, Complex.zero_re]
    exact ⟨[], by simp [z]⟩
  | succ k ih =>
    by_cases stay : walk S X k y = 0
    · rw [recursion] at h
      have ne : (∑ s ∈ S, (walk S X k y -
          (walk S X k (y + s) + walk S X k (y - s)) / 2)) ≠ 0 := by
        intro e
        rw [e, stay, zero_div, sub_zero] at h
        exact h rfl
      obtain ⟨s, hs, t⟩ := exists_ne_zero_of_sum_ne_zero ne
      by_cases plus : walk S X k (y + s) = 0
      · have minus : walk S X k (y - s) ≠ 0 := by
          intro e
          simp [stay, plus, e] at t
        obtain ⟨l, hl, eq, le⟩ := ih minus
        refine ⟨s :: l, ?_, by rw [List.sum_cons, eq, add_sub_cancel], Nat.succ_le_succ le⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl hs
        exact hl _ hx
      · obtain ⟨l, hl, eq, le⟩ := ih plus
        refine ⟨-s :: l, ?_, by rw [List.sum_cons, eq, add_comm y, neg_add_cancel_left],
          Nat.succ_le_succ le⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr (by simpa using hs)
        exact hl _ hx
    · obtain ⟨l, hl, eq, le⟩ := ih stay
      exact ⟨l, hl, eq, le.step⟩

end BabaiDiameter.LogLog.ShortSums
