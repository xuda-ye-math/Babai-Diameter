import BabaiDiameter.Walk.Mixture
import BabaiDiameter.Walk.Paths

/-! The symmetric step distribution at the selected pair of witnesses.
Its conjugation bound holds simultaneously at every shorter scale. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real

noncomputable def minorWeight (k X : ℝ) := exp (-(k*log X/20))
noncomputable def stepWeight (k X : ℝ) (m : ℕ) := normalizer (weight m) (minorWeight k X)

theorem minorWeight_pos (k X : ℝ) : 0 < minorWeight k X := exp_pos _

theorem stepWeight_min (k X : ℝ) (m : ℕ) : 1 ≤ stepWeight k X m := by
  unfold stepWeight normalizer
  linarith only [weight_pos m,minorWeight_pos k X]

namespace FailedWindow.Selected
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : FailedWindow k X S v R A r} (s : h.Selected i j m)

noncomputable def components : Mixture G where
  main := signedOrbit s.principal (h.witness (i+1))
  other := signedOrbit s.secondary (h.witness i)
  first := signedOrbit s.principal (h.witness i)
  second := signedOrbit s.translated (h.witness i)
  third := signedOrbit (convolve h.smoothLaw s.primaryVisits) (h.witness i)
  fourth := signedOrbit (convolve h.smoothLaw s.translatedVisits) (h.witness i)

noncomputable def stepLaw : Law G :=
  s.components.law (weight_pos m).le (minorWeight_pos k X).le

theorem step_symmetric : SymmetricLaw s.stepLaw :=
  s.components.symmetric _ _ (symmetrize_symmetric _) (symmetrize_symmetric _)
    (symmetrize_symmetric _) (symmetrize_symmetric _) (symmetrize_symmetric _)
    (symmetrize_symmetric _)

theorem translated_eq : s.translated =
    convolve h.smoothLaw (s.plusLaw.map fun g => g*h.conjugator i) := by
  rw [translated,principal,← convolve_point_right,← convolve_point_right,convolve_assoc]

theorem step_conjugation {a : ℝ} (ha : 1 < a) (less : a < walkScale k X) :
    ConjugationBound (geometric h.letters ha) s.stepLaw ((1-a / walkScale k X)⁻¹) := by
  have dm := geometric_domination h.letters h.critical.regime.walkScale_large ha less
  refine s.components.conjugation _ _ (signedOrbit_smooth dm s.plusLaw _)
    (signedOrbit_smooth dm s.minusLaw _) (signedOrbit_smooth dm s.plusLaw _) ?_
    (signedOrbit_smooth dm s.primaryVisits _) (signedOrbit_smooth dm s.translatedVisits _)
  change ConjugationBound _ (signedOrbit s.translated _) _
  rw [s.translated_eq]
  exact signedOrbit_smooth dm _ _

theorem step_ex (f : G → ℝ) :
    stepWeight k X m * s.stepLaw.ex f =
      s.components.main.ex f + weight m * s.components.other.ex f +
        minorWeight k X * (s.components.first.ex f + s.components.second.ex f +
          s.components.third.ex f + s.components.fourth.ex f) :=
  s.components.scale _ _ f

theorem step_component (f : G → ℝ) (hf : ∀ g, 0 ≤ f g) :
    let Z := stepWeight k X m * s.stepLaw.ex f
    s.components.main.ex f ≤ Z ∧ weight m * s.components.other.ex f ≤ Z ∧
    minorWeight k X * s.components.first.ex f ≤ Z ∧ minorWeight k X * s.components.second.ex f ≤ Z ∧
    minorWeight k X * s.components.third.ex f ≤ Z ∧ minorWeight k X * s.components.fourth.ex f ≤ Z :=
  s.components.component _ _ f hf

end FailedWindow.Selected
end BabaiDiameter
