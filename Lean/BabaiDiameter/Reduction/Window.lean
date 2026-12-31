import BabaiDiameter.Foundations.Displacement
import BabaiDiameter.Foundations.Conjugates
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A radius given by a real power of the size parameter. -/

set_option autoImplicit false

namespace BabaiDiameter
open Real Finset Vtlean.NonVN Matrix
universe u
variable {G : Type u} [Group G] [Fintype G] {k X : ℝ} {S : Finset G} {v : G → ℝ}

noncomputable def radiusScale (k X : ℝ) : ℝ := exp (k * log X)

end BabaiDiameter
