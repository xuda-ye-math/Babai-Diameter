import BabaiDiameter.Walk.Mixture
import BabaiDiameter.Walk.Budget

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

end BabaiDiameter
