import BabaiDiameter.LogLog.PackingSmallCore
import BabaiDiameter.LogLog.PackingOrbit
import BabaiDiameter.LogLog.PackingWalk

/-! A bound for joint permutations of disjoint small blocks with sparse short relations. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Packing
open Real Subgroup Vtlean.NonVN
open scoped Classical

theorem SmallBlocks.orbit_bound : SmallBlocks.OrbitBound := by
  intro I _ K big
  exact orbit_quotient K (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) big)

theorem SmallBlocks.walk_bound : SmallBlocks.WalkBound := @Packing.walk

end BabaiDiameter.LogLog.Packing
