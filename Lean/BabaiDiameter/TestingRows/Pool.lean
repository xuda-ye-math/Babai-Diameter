import BabaiDiameter.Selection.Permutation
import BabaiDiameter.Columns.TargetSize
import BabaiDiameter.Columns.Witness

/-! All short rows with admissible commutators have few distinct columns per block. -/
set_option autoImplicit false
namespace BabaiDiameter.TestingRows
open Phases Blocks Columns Selection Finset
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

variable (w : Common V s Y D χ T R) (h : Setting V s Y D M e π χ)
include w h

theorem row (a : x ∈ D) (b : Within V s Y 70 x) : Row V s Y D π T x :=
  fun _ m => h.pair a b (w.small _ m).1 (w.small _ m).2 (by decide) (by decide)

theorem one : 1 ∈ T := w.initial _ D.one_mem (h.chart.id _)

omit w in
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

abbrev Tests (Z : J → Finset (α → ℂˣ)) := Σ j, (Z j) × (Z j)

omit w in
theorem size [Fintype J] {Z : J → Finset (α → ℂˣ)}
    (small : ∀ j, (Z j).card ≤ 2*dim e j^2) : (Fintype.card (Tests Z):ℝ) ≤ Y^9 := by
  unfold Tests
  rw [Fintype.card_sigma,Nat.cast_sum]
  have sz := (Nat.cast_le.mpr (Fintype.card_le_of_surjective _ h.onto)).trans h.chart.size
  have b (j : J) (_ : j ∈ univ) :
      (Fintype.card ((Z j) × (Z j)):ℝ) ≤ (Y^3)^2 := by
    rw [Fintype.card_prod,Fintype.card_coe,Nat.cast_mul,← sq]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) ((Nat.cast_le.mpr (small j)).trans (h.count_fit j)) _
  apply (sum_le_sum b).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right sz (sq_nonneg _)).trans
  rw [← pow_mul,← pow_succ']
  exact pow_le_pow_right₀ h.chart.one (by decide)

end BabaiDiameter.TestingRows
