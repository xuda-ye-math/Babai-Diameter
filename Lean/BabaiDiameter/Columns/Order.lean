import BabaiDiameter.Columns.Reach

/-! Uniform bounds for all column groups on a test window. -/
set_option autoImplicit false
namespace BabaiDiameter.Columns
open Phases Blocks Subgroup
open scoped commutatorElement
variable {I J G H : Type*} [Group G] [Group H] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {x y z : G} {T R : Set G} {m n k : ℕ} {j : J}
variable [DecidableEq J]

omit [DecidableEq J] in
theorem column_mem (χ : J → G → ℂˣ) (j : J) (p : x ∈ T) :
    column χ j T x ∈ colGroup χ j T :=
  subset_closure (Set.mem_image_of_mem _ p)

namespace Setting
variable (h : Setting V s Y D M e π χ)
include h

theorem represented (w : Window V s Y D T) (j : J) :
    (colGroup χ j T : Set (T → ℂˣ)) ⊆ reached V s Y D χ j T (2*dim e j^2) := by
  have f := h.chart
  apply covers _ _ (reached_finite V s Y D χ j T) _ _ (h.step w j) (h.count w j)
  · intro m n le
    exact Set.image_mono (slice_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (f.nn _)))
  · refine ⟨1,⟨D.one_mem,V.one (by simp)⟩,column_one h.toSystem j T⟩

theorem finite (w : Window V s Y D T) (j : J) : Finite (colGroup χ j T) :=
  ((reached_finite V s Y D χ j T _).subset (h.represented w j)).to_subtype

theorem order (w : Window V s Y D T) (j : J) : Nat.card (colGroup χ j T) ≤ 2*dim e j^2 := by
  rw [show Nat.card (colGroup χ j T) = (colGroup χ j T : Set (T → ℂˣ)).ncard from
    Nat.card_coe_set_eq _]
  exact (Set.ncard_le_ncard (h.represented w j) (reached_finite V s Y D χ j T _)).trans
    (h.count w j)

theorem lift_column (w : Window V s Y D T) (a : colGroup χ j T) :
    ∃ x ∈ D, Within V s Y 60 x ∧ column χ j T x = a.val := by
  obtain ⟨x,p,c⟩ := h.represented w j a.property
  exact ⟨x,p.1,h.room (j:=j) le_rfl p,c⟩

end Setting

end BabaiDiameter.Columns
