import BabaiDiameter.Commuting.Difference
import BabaiDiameter.Columns.TargetSize
import BabaiDiameter.Columns.Witness

/-! All short rows with admissible commutators have few distinct columns per block. -/
set_option autoImplicit false
namespace BabaiDiameter.TestingRows
open Phases Blocks Columns Finset
open scoped commutatorElement
open Real (log log_le_log log_pow log_mul log_nonneg log_le_sub_one_of_pos)
variable {I J G H α : Type*} [Group G] [Group H] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {x y z : G} {T R : Set G} {m n k : ℕ} {j : J}
variable [DecidableEq J]

def Row (V : BallSystem G) (s Y : ℝ) (D : Subgroup G)
    (π : G → Equiv.Perm J) (T : Set G) (x : G) : Prop :=
  ∀ a ∈ T, Pair V s Y (axis D) π x a

variable (h : Setting V s Y D M e π χ)
include h

theorem pool [Finite G] (T : Set G) :
    ∃ Z : J → Finset (T → ℂˣ), (∀ j, (Z j).card ≤ 2*dim e j^2) ∧
      ∀ x, Row V s Y D π T x → ∀ j, column χ j T x ∈ Z j := by
  classical
  let P := {x | Row V s Y D π T x}
  let f (j : J) := (Set.toFinite (column χ j T '' P))
  refine ⟨fun j => (f j).toFinset,fun j => count_columns h.toSystem _ _ ?_,fun x p j =>
    (f j).mem_toFinset.mpr ⟨x,p,rfl⟩⟩
  intro v a
  exact (f j).mem_toFinset.mp a

end BabaiDiameter.TestingRows
