import BabaiDiameter.Second.Expand
import BabaiDiameter.Testing.Gaps
import BabaiDiameter.Dimension.Capacity
import BabaiDiameter.Segment.Net
import BabaiDiameter.Segment.Variance
import BabaiDiameter.Walk.Length
import Mathlib.Analysis.Matrix.Spectrum

/-! Applying the local obstruction to a rescaled family of displacement balls. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real Finset
universe u
variable {G : Type u} [Group G] {b r t : ℝ}

noncomputable def BallSystem.dilate (V : BallSystem G) (hb : 0 ≤ b) : BallSystem G where
  sets := fun r => V.sets (r*b)
  one := fun hr => V.one (mul_nonneg hr hb)
  inv := fun hx => V.inv hx
  mono := fun le => V.mono (mul_le_mul_of_nonneg_right le hb)
  mul := by
    intro r t x y hr ht hx hy
    rw [add_mul]
    exact V.mul (mul_nonneg hr hb) (mul_nonneg ht hb) hx hy

end BabaiDiameter
