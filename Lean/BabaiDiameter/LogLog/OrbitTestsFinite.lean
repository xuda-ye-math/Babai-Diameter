import BabaiDiameter.LogLog.OrbitTestsStable

/-! Centralizer tests for an orbit within a word ball. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Vtlean.NonVN

theorem orbit_tests {G : Type} [Group G] [Finite G] (S : Finset G) (A C : Set G)
    (m L : ℕ) (_mp : 1 ≤ m) (_lp : 1 ≤ L)
    (short : ShortChains (C ∪ {x | ∃ a ∈ A, ∃ g ∈ ball S (m : ℝ), g * a * g⁻¹ = x}) m) :
    ∃ T : Finset G, T.card < m ∧
      (∀ x ∈ T, ∃ a ∈ A, ∃ g ∈ ball S (m : ℝ), g * a * g⁻¹ = x) ∧
      ∀ y : G, (∀ g ∈ ball S (L : ℝ), g * y * g⁻¹ ∈ C) → (∀ x ∈ T, Commute y x) →
        ∀ a ∈ A, ∀ g ∈ ball S (L : ℝ), Commute y (g * a * g⁻¹) := by
  have eq : {x | ∃ a ∈ A, ∃ g ∈ ball S (m : ℝ), g * a * g⁻¹ = x} = conjugates S A m := by
    ext x
    exact ⟨fun ⟨a, ha, g, hg, e⟩ => ⟨g, hg, a, ha, e⟩,
      fun ⟨g, hg, a, ha, e⟩ => ⟨a, ha, g, hg, e⟩⟩
  rw [eq] at short
  obtain ⟨j, lt, stable⟩ := OrbitTests.stable S A C short
  obtain ⟨T, card, mem, test⟩ := OrbitTests.select (OrbitTests.conj_mono lt.le) short
  refine ⟨T, card, ?_, ?_⟩
  · intro x hx
    obtain ⟨g, hg, a, ha, e⟩ := mem x hx
    exact ⟨a, ha, g, ball_mono (Nat.cast_le.mpr lt.le) hg, e⟩
  · intro y inside pass
    have hy : y ∈ C := by simpa using inside 1 (one_ball _ _)
    exact OrbitTests.propagate stable inside (test y hy pass)

end BabaiDiameter.LogLog
