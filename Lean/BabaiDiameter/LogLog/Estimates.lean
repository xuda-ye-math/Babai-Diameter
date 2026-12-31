import BabaiDiameter.LogLog.SocleLift
import BabaiDiameter.Exceptional.All
import BabaiDiameter.Exceptional.Conclusion

/-! Uniform estimates supplied by the classification. The size cutoff
for generation may be chosen independently for each application. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Layers

structure Estimates where
  C : ℝ
  b : ℕ
  n : ℕ
  large : 1 ≤ C
  degree : Expenses.DegreeBound.{0} C
  outer : Passes.OuterIndex.{0} b
  generate : ∀ {J : Type} [Group J] [Finite J] {V : BallSystem J} {S : Finset J} {s Z : ℝ},
    2 ≤ Z → Generating V S s Z →
    Controlled V (s*Z^n) (residual (factorLimit Z) (⊤ : Subgroup J)) ∧
    ∀ {F : Type} [Group F] [Finite F] (φ : J →* F), Function.Surjective φ →
    Socle.Reduced F → Small (factorLimit Z) (⊤ : Subgroup F) →
    ∀ x ∈ Socle.soc F, ∃ y ∈ V.sets (s*Z^n), φ y = x

open BabaiDiameter.Uniform TauCeti
theorem estimates (cfsg : ClassificationStatement.{0}) : Nonempty Estimates := by
  let D := max Exceptional.constant (max 1 (4*(sporadicMaximum:ℝ)))
  let B := max Exceptional.exponent (max sporadicIndex (max 1 six))
  have h : ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T],
      ¬ IsMulCommutative T → ¬ IsAlternatingCopy T → Bounds T D B := by
    intro T _ _ _ na other
    rcases nonabelian_cases cfsg T na with alt|⟨i,⟨e⟩⟩|⟨j,⟨e⟩⟩
    · exact (other alt).elim
    · let : Finite i.Group := Finite.of_equiv T e.toEquiv
      let : Fintype i.Group := Fintype.ofFinite _
      let : IsSimpleGroup i.Group := e.symm.isSimpleGroup
      exact ((Exceptional.families.lie i (noncomm_image e na)).equiv e).mono
        (le_max_left ..) (le_max_left ..)
    · exact sporadic (le_max_of_le_right (le_max_right ..))
        (le_max_of_le_right (le_max_left ..)) j e
  have low : 1 ≤ D := le_max_of_le_right (le_max_left ..)
  have deg : Expenses.DegreeBound.{0} D := fun T _ _ _ na other => (h T na other).degree
  have out : Passes.OuterIndex.{0} B := by
    intro T _ _ _ na
    by_cases alt : IsAlternatingCopy T
    · exact alternating (b:=B)
        (le_max_of_le_right (le_max_of_le_right (le_max_left ..)))
        (le_max_of_le_right (le_max_of_le_right (le_max_right ..))) alt
    exact (h T na alt).outer
  obtain ⟨n,cost⟩ := generation deg low out
  exact ⟨D,B,n,low,deg,out,cost⟩

end BabaiDiameter.LogLog
