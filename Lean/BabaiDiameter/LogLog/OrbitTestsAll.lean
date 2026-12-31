import BabaiDiameter.LogLog.OrbitTestsFinite
import BabaiDiameter.LogLog.OrbitTestsClosure

/-! Short tests that certify commutation with the entire generated orbit. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Vtlean.NonVN

theorem orbit_all {G : Type} [Group G] [Finite G] (S : Finset G) (A C : Set G)
    (m L : ℕ) (mp : 1 ≤ m) (lp : 1 ≤ L)
    (short : ShortChains (C ∪ {x | ∃ a ∈ A, ∃ g ∈ ball S (m : ℝ), g * a * g⁻¹ = x}) m)
    (size : Real.log (Nat.card G) < L * Real.log 2) :
    ∃ T : Finset G, T.card < m ∧
      (∀ x ∈ T, ∃ a ∈ A, ∃ g ∈ ball S (m : ℝ), g * a * g⁻¹ = x) ∧
      ∀ y : G, (∀ g ∈ ball S (L : ℝ), g * y * g⁻¹ ∈ C) → (∀ x ∈ T, Commute y x) →
        ∀ a ∈ A, ∀ g ∈ Subgroup.closure (S : Set G), Commute y (g * a * g⁻¹) := by
  obtain ⟨T, card, mem, test⟩ := orbit_tests S A C m L mp lp short
  exact ⟨T, card, mem, fun y inside pass => OrbitTests.full size (test y inside pass)⟩

namespace OrbitTests
variable {s : Scales} {f : Frame s} {S : Finset f.Q} {x g : f.Q} {n : ℕ}

theorem frame_length (letters : S ⊆ f.V.sets ((s.P : ℝ) ^ 60))
    (seed : x ∈ f.V.sets ((s.P : ℝ) ^ 60)) (small : (n : ℝ) ≤ (s.P : ℝ) ^ 2)
    (hg : g ∈ ball S (n : ℝ)) :
    g * x * g⁻¹ ∈ f.V.sets ((s.P : ℝ) ^ 100) := by
  have reach := f.V.words (by positivity : 0 ≤ (s.P : ℝ) ^ 60) (Nat.cast_nonneg n) letters hg
  have cost : (n : ℝ) * (s.P : ℝ) ^ 60 ≤ (s.P : ℝ) ^ 62 := by
    rw [show (s.P : ℝ) ^ 62 = (s.P : ℝ) ^ 2 * (s.P : ℝ) ^ 60 from pow_add _ 2 60]
    exact mul_le_mul_of_nonneg_right small (by positivity)
  apply f.V.mono _ (f.V.conjugate (by positivity : 0 ≤ (s.P : ℝ) ^ 62)
    (by positivity : 0 ≤ (s.P : ℝ) ^ 60) (f.V.mono cost reach) seed)
  have a := pow_le_pow_right₀ s.P1 (by decide : 60 ≤ 62)
  have b : 3 * (s.P : ℝ) ^ 62 ≤ (s.P : ℝ) ^ 100 := by
    apply (mul_le_mul_of_nonneg_right (by linarith only [s.P_large] : 3 ≤ (s.P : ℝ))
      (by positivity : 0 ≤ (s.P : ℝ) ^ 62)).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ s.P1 (by decide)
  linarith only [a, b]

end OrbitTests
end BabaiDiameter.LogLog
