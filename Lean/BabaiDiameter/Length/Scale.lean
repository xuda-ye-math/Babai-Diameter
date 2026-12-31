import BabaiDiameter.Length.Radius
import BabaiDiameter.Dimension.Capacity
import BabaiDiameter.Segment.Net
import BabaiDiameter.Segment.Variance
import BabaiDiameter.Radial.Hitting
import BabaiDiameter.Walk.Length

/-! The polynomial enlargement for local sections fits in one model scale. -/
set_option autoImplicit false
namespace BabaiDiameter.Length
open Real Layers Subgroup
variable {G : Type*} [Group G]

noncomputable def stretch (X : ℝ) := X^(10^7)

end BabaiDiameter.Length
