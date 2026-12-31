import BabaiDiameter.LogLog.BridgeAnchorAction

/-! Approximate intertwining of the differential at the anchor point. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

theorem hs2_triangle_double {d : ℕ} {A B C : E d →L[ℝ] E d} {r : ℝ}
    (ab : √(hs2 (A-B)) ≤ r) (bc : √(hs2 (B-C)) ≤ r) :
    √(hs2 (A-C)) ≤ 2*r := by
  obtain ⟨p,h⟩ := sqrt_le_iff.mp ab
  have k := (sqrt_le_iff.mp bc).2
  exact sqrt_le_iff.mpr ⟨by positivity, (hs2_difference A B C).trans
    (by linarith only [h,k])⟩

end BabaiDiameter.LogLog.Bridge
