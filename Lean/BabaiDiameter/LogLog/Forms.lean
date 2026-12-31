import BabaiDiameter.LogLog.Uniform

/-! Uniform bounds on every generating set, the maximum over generating
sets, and the length of a word for each group element. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Real Subgroup
universe u

/-- The logarithmic formulation of the uniform diameter bound. -/
theorem log_diameter (cfsg : TauCeti.ClassificationStatement.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
      ¬ IsMulCommutative G → ∀ S : Set G, closure S = ⊤ →
        log ((SimpleGraph.mulCayley S).diam : ℝ) ≤
          C * log (⌈log (Nat.card G : ℝ)⌉₊ : ℝ) * log (log (⌈log (Nat.card G : ℝ)⌉₊ : ℝ)) := by
  obtain ⟨C,pos,h⟩ := uniform.{u} cfsg
  exact ⟨C,pos,fun G _ _ _ na => diameter_iff_log.mp (h G na)⟩

/-- The real-power formulation for an arbitrary generating set. -/
theorem power (cfsg : TauCeti.ClassificationStatement.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
      ¬ IsMulCommutative G → ∀ S : Set G, closure S = ⊤ →
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤
          (⌈log (Nat.card G : ℝ)⌉₊ : ℝ) ^ (C * log (log (⌈log (Nat.card G : ℝ)⌉₊ : ℝ))) := by
  obtain ⟨C,pos,h⟩ := uniform.{u} cfsg
  exact ⟨C,pos,fun G _ _ _ na => (diameter_iff_power na).mp (h G na)⟩

/-- The maximum is attained on a generating set of the same group. -/
theorem max_diameter (cfsg : TauCeti.ClassificationStatement.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
      ¬ IsMulCommutative G → (maximumDiameter G : ℝ) ≤
        (⌈log (Nat.card G : ℝ)⌉₊ : ℝ) ^ (C * log (log (⌈log (Nat.card G : ℝ)⌉₊ : ℝ))) := by
  obtain ⟨C,pos,h⟩ := uniform.{u} cfsg
  exact ⟨C,pos,uniform_iff_maximum.mp h⟩

/-- The power bound on word length is equivalent with the very same constant. -/
theorem diameter_iff_power_words {C : ℝ} {G : Type u} [Group G] [Finite G]
    [IsSimpleGroup G] (na : ¬ IsMulCommutative G) : DiameterAt C G ↔
    ∀ S : Set G, closure S = ⊤ →
      WordBound S ((scale (Nat.card G) : ℝ) ^ (C * log (log (scale (Nat.card G))))) := by
  rw [power_eq (le_scale na)]
  exact diameter_iff_words

/-- Every element is the product of a word in generators and inverses. -/
theorem words (cfsg : TauCeti.ClassificationStatement.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
      ¬ IsMulCommutative G → ∀ S : Set G, closure S = ⊤ →
        WordBound S ((⌈log (Nat.card G : ℝ)⌉₊ : ℝ) ^ (C * log (log (⌈log (Nat.card G : ℝ)⌉₊ : ℝ)))) := by
  obtain ⟨C,pos,h⟩ := uniform.{u} cfsg
  exact ⟨C,pos,fun G _ _ _ na => (diameter_iff_power_words na).mp (h G na)⟩

end BabaiDiameter.LogLog
