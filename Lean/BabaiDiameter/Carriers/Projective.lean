import BabaiDiameter.Carriers.Points
import CFSG.Open.StatedDefs

/-! Mapping a stated projective group onto a central quotient of matrices. -/
set_option autoImplicit false
namespace BabaiDiameter.Carriers
open LowDegree CFSG.Open Matrix
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  (H : Subgroup (GL I K))

abbrev projection : H →* StatedProj H :=
  QuotientGroup.mk' ((StatedScalars I K).subgroupOf H)

theorem onto : Function.Surjective (projection H) := QuotientGroup.mk'_surjective _

theorem scalar_kernel : (projection H).ker ≤ Subgroup.center H := by
  rw [projection,QuotientGroup.ker_mk',StatedScalars,← GeneralLinearGroup.center_eq_range_scalar]
  intro x hx
  exact Subgroup.mem_center_iff.mpr fun y =>
    Subtype.ext (Subgroup.mem_center_iff.mp (Subgroup.mem_subgroupOf.mp hx) y.val)

end BabaiDiameter.Carriers
