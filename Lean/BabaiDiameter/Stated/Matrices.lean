import BabaiDiameter.Carriers.Projective
import BabaiDiameter.Linear.Deviation

/-! Faithful natural actions of matrix subgroups and the rank of a displacement. -/
set_option autoImplicit false
namespace BabaiDiameter.Stated
open CFSG.Open Matrix Module Carriers
open Real (log log_le_log log_nonneg log_pow)
variable {G K I : Type} [Group G] [Field K] [Fintype I] [DecidableEq I]
  {H : Subgroup (GL I K)}

noncomputable def action (H : Subgroup (GL I K)) : H →* ((I → K) ≃ₗ[K] (I → K)) :=
  (GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K _)).toMonoidHom.comp H.subtype

theorem faithful (H : Subgroup (GL I K)) : Function.Injective (action H) :=
  (GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K _)).injective.comp H.subtype_injective

theorem displacement (x : H) :
    Natural.weight (action H) x = (((x.val : Matrix I I K) - 1).rank : ℝ) := by
  have eq : Natural.delta (action H) x = ((x.val : Matrix I I K) - 1).mulVecLin := by
    apply LinearMap.ext
    intro v
    rw [Natural.delta_apply,mulVecLin_apply,sub_mulVec,one_mulVec]
    rfl
  rw [Natural.weight,Natural.moved,eq,Matrix.rank]

def HasRoot (H : Subgroup (GL I K)) : Prop :=
  ∃ x : H, x.val ∉ StatedScalars I K ∧ ((x.val : Matrix I I K) - 1).rank ≤ 100

end BabaiDiameter.Stated
