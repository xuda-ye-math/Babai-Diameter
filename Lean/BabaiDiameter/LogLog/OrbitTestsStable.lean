import BabaiDiameter.LogLog.OrbitTestsSelect

/-! Propagate a stable centralizer condition along every prefix of a word. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.OrbitTests
open Vtlean.NonVN
open scoped Pointwise
variable {G : Type} [Group G] {S : Finset G} {A C : Set G} {j L : ℕ}

theorem split {n : ℕ} {g : G} (hg : g ∈ ball S ((n + 1 : ℕ) : ℝ)) :
    ∃ s ∈ ball S 1, ∃ w ∈ ball S (n : ℝ), s * w = g := by
  classical
  rw [ball, Nat.floor_natCast, pow_succ', Finset.mem_mul] at hg
  obtain ⟨s, hs, w, hw, eq⟩ := hg
  exact ⟨s, by rwa [ball, Nat.floor_one, pow_one], w, by rwa [ball, Nat.floor_natCast], eq⟩

theorem extend {s y : G} (hs : s ∈ ball S 1)
    (pass : ∀ t ∈ conjugates S A (j + 1), Commute y t) :
    ∀ t ∈ conjugates S A j, Commute (s * y * s⁻¹) t := by
  rintro _ ⟨g, hg, a, ha, rfl⟩
  have len : s⁻¹ * g ∈ ball S ((j + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_succ, add_comm]
    exact mem_ball_mul zero_le_one (Nat.cast_nonneg _) (mem_ball_inv hs) hg
  have h := (pass _ ⟨s⁻¹ * g, len, a, ha, rfl⟩).conj s
  rwa [show s * (s⁻¹ * g * a * (s⁻¹ * g)⁻¹) * s⁻¹ = g * a * g⁻¹ by group] at h

theorem propagate (stable : ∀ y ∈ C, (∀ t ∈ conjugates S A j, Commute y t) →
      ∀ t ∈ conjugates S A (j + 1), Commute y t)
    {y : G} (inside : ∀ g ∈ ball S (L : ℝ), g * y * g⁻¹ ∈ C)
    (pass : ∀ t ∈ conjugates S A j, Commute y t) :
    ∀ a ∈ A, ∀ g ∈ ball S (L : ℝ), Commute y (g * a * g⁻¹) := by
  classical
  have walk (n : ℕ) (le : n ≤ L) (g : G) (hg : g ∈ ball S (n : ℝ)) :
      ∀ t ∈ conjugates S A j, Commute (g * y * g⁻¹) t := by
    induction n generalizing g with
    | zero =>
      rw [ball, Nat.floor_natCast, pow_zero, Finset.mem_one] at hg
      simpa only [hg, one_mul, inv_one, mul_one] using pass
    | succ n ih =>
      obtain ⟨s, hs, w, hw, rfl⟩ := split hg
      have sub : n ≤ L := Nat.le_of_succ_le le
      have ok := stable _ (inside w (ball_mono (Nat.cast_le.mpr sub) hw)) (ih sub w hw)
      rw [show s * w * y * (s * w)⁻¹ = s * (w * y * w⁻¹) * s⁻¹ by group]
      exact extend hs ok
  intro a ha g hg
  have start : a ∈ conjugates S A j := ⟨1, one_ball _ _, a, ha, by simp⟩
  have h := (walk L le_rfl g⁻¹ (mem_ball_inv hg) _ start).conj g
  rwa [show g * (g⁻¹ * y * (g⁻¹)⁻¹) * g⁻¹ = y by group] at h

end BabaiDiameter.LogLog.OrbitTests
