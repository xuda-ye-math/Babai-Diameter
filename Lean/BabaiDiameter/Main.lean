import BabaiDiameter.LogLog.Forms

/-! Theorem 1. One absolute constant works for all nonabelian finite
simple groups and for every choice of generators. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Real Subgroup
universe u

/-- Proposition 1. No classification premise is required for the alternating bound. -/
theorem proposition_one :
    ∃ c : ℕ, ∀ n : ℕ, 5 ≤ n → maximumDiameter (alternatingGroup (Fin n)) ≤ n ^ c := by
  obtain ⟨c,h⟩ := alternating_polynomial
  refine ⟨c,?_⟩
  intro n hn
  obtain ⟨S,gen,eq⟩ := maximum_attained (alternatingGroup (Fin n))
  rw [← eq]
  exact h n hn S gen

/-- The classification statement concerns groups in universe zero.
The conclusion holds in any universe. -/
theorem main : LogLogTarget.{u} := uniform

/-- The exponential form with the order scale expanded. -/
theorem diameter (cfsg : TauCeti.ClassificationStatement.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
      ¬ IsMulCommutative G → ∀ S : Set G, closure S = ⊤ →
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤
          exp (C * log (⌈log (Nat.card G : ℝ)⌉₊ : ℝ) * log (log (⌈log (Nat.card G : ℝ)⌉₊ : ℝ))) := by
  simp only [mul_assoc]
  exact main cfsg

/-- A common constant for the maximum, the logarithmic bound and word witnesses.
There is no symmetry condition on the generating set. -/
theorem theorem_one (cfsg : TauCeti.ClassificationStatement.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
      ¬ IsMulCommutative G → ∀ S : Set G, closure S = ⊤ →
        let X : ℝ := (⌈log (Nat.card G : ℝ)⌉₊ : ℝ)
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ maximumDiameter G ∧
        (maximumDiameter G : ℝ) ≤ X ^ (C * log (log X)) ∧
        log ((SimpleGraph.mulCayley S).diam : ℝ) ≤ C * log X * log (log X) ∧
        WordBound S (X ^ (C * log (log X))) := by
  obtain ⟨C,pos,h⟩ := uniform.{u} cfsg
  refine ⟨C,pos,?_⟩
  intro G _ _ _ na S gen
  have witness := (diameter_iff_power_words na).mp (h G na) S gen
  exact ⟨Nat.cast_le.mpr (le_maximum gen),uniform_iff_maximum.mp h G na,
    diameter_iff_log.mp (h G na) S gen,witness⟩

end BabaiDiameter.LogLog
