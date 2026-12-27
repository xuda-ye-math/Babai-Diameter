import BabaiDiameter.Exceptional.All
import BabaiDiameter.Exceptional.Conclusion

/-! The uniform quasipolynomial diameter bound, conditional only on the classification. -/

set_option autoImplicit false
namespace BabaiDiameter
universe u

/-- Write X for the ceiling of the natural logarithm of the order of the group.
A single positive constant C bounds the undirected Cayley diameter by exp(C (log X)²)
for every nonabelian finite simple group and every generating set. -/
theorem diameter (cfsg : TauCeti.ClassificationStatement.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
      ¬ IsMulCommutative G → ∀ S : Set G, Subgroup.closure S = ⊤ →
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤
          Real.exp (C * Real.log (⌈Real.log (Nat.card G : ℝ)⌉₊ : ℝ) ^ 2) :=
  Exceptional.families.diameter cfsg

/-- The implication with the classification hypothesis and diameter statement bundled as Target. -/
theorem main : Target.{u} := diameter

/-- Equivalently, each element has a word of bounded length in generators and inverses. -/
theorem words (cfsg : TauCeti.ClassificationStatement.{0}) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
      ¬ IsMulCommutative G → ∀ S : Set G, Subgroup.closure S = ⊤ →
        WordBound S (Real.exp (C * Real.log (scale (Nat.card G) : ℝ) ^ 2)) :=
  quasipolynomial_iff_words.mp (diameter cfsg)

end BabaiDiameter
