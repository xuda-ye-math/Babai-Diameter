import BabaiDiameter.Smoothing.Geometric
import BabaiDiameter.Walk.Variation

/-! Moments of a subadditive displacement at a geometric stopping time.
The estimates use renewal and do not require a law on infinite paths. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real
variable {G : Type*} [Group G] [Fintype G] {σ : Law G} {a R : ℝ}

theorem scaled_renewal (σ : Law G) (ha : 1 < a) (f : G → ℝ) :
    a * (geometric σ ha).ex f =
      f 1 + (a-1) * (convolve σ (geometric σ ha)).ex f := by
  have ap := zero_lt_one.trans ha
  rw [geometric_renewal σ ha f,survival]
  field_simp

end BabaiDiameter
