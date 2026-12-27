import BabaiDiameter.Uniform.Sporadic
import BabaiDiameter.Uniform.Alternating
import BabaiDiameter.Models.Matrix

/-! The two remaining uniform estimates only need Lie-type carriers. -/
set_option autoImplicit false
namespace BabaiDiameter.Uniform
open FactorAction Real
variable {G H : Type*} [Group G] [Group H] {C D : ℝ} {b a n f p q d : ℕ}

open TauCeti
universe u

def Lie (C : ℝ) (b : ℕ) : Prop :=
  ∀ i : ValidLieTypeIndex, ∀ [Fintype i.Group] [IsSimpleGroup i.Group],
    ¬ IsMulCommutative i.Group → Bounds i.Group C b

theorem complete (cfsg : ClassificationStatement.{0}) (est : Lie C b) :
    QuasipolynomialDiameter.{u} := by
  let D := max C (max 1 (4*(sporadicMaximum:ℝ)))
  let B := max b (max sporadicIndex (max 1 six))
  have h : ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T],
      ¬ IsMulCommutative T → ¬ IsAlternatingCopy T → Bounds T D B := by
    intro T _ _ _ na other
    rcases nonabelian_cases cfsg T na with alt|⟨i,⟨e⟩⟩|⟨j,⟨e⟩⟩
    · exact (other alt).elim
    · let : Finite i.Group := Finite.of_equiv T e.toEquiv
      let : Fintype i.Group := Fintype.ofFinite _
      let : IsSimpleGroup i.Group := e.symm.isSimpleGroup
      exact ((est i (noncomm_image e na)).equiv e).mono (le_max_left ..) (le_max_left ..)
    · exact sporadic (le_max_of_le_right (le_max_right ..))
        (le_max_of_le_right (le_max_left ..)) j e
  apply Models.of_estimates (C:=D) (b:=B) cfsg
  · exact fun T _ _ _ na other => (h T na other).degree
  · exact le_max_of_le_right (le_max_left ..)
  intro T _ _ _ na
  by_cases alt : IsAlternatingCopy T
  · exact alternating (b:=B)
      (le_max_of_le_right (le_max_of_le_right (le_max_left ..)))
      (le_max_of_le_right (le_max_of_le_right (le_max_right ..))) alt
  exact (h T na alt).outer

end BabaiDiameter.Uniform
