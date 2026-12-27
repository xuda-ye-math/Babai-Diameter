import BabaiDiameter.TestingRows.Pool
import BabaiDiameter.Selection.Products

/-! An ordered product in the group realizes simultaneous products of phase values. -/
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

variable (w : Common V s Y D χ T R) (h : Setting V s Y D M e π χ)
include w h

theorem realize [Fintype α] (f : α → T) (le : (Fintype.card α:ℝ) ≤ Y^9) (A : Finset α) :
    ∃ u ∈ D, u ∈ V.sets (A.card * (s*Y^56)) ∧ ∀ x, Row V s Y D π T x →
      Pair V s Y (axis D) π x u ∧ ∀ j, χ j ⁅x,u⁆ = ∏ i ∈ A, column χ j T x (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨1,D.one_mem,V.one (by simp),fun x p => ⟨⟨(p _ (one w h)).left,
      fixed_one h.toSystem.toAction _,by simp⟩,?_⟩⟩
    intro j
    simp [h.toSystem.identity]
  | @insert i A out ih =>
    obtain ⟨u,a,b,t⟩ := ih
    have c := w.small _ (f i).2
    have d := D.mul_mem c.1 a
    have m : (f i).val*u ∈ V.sets ((insert i A).card*(s*Y^56)) := by
      rw [card_insert_of_notMem out,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      exact V.mul (h.chart.nn _) (mul_nonneg (by positivity) (h.chart.nn _)) c.2 b
    have r := h.fixedOn d (V.mono (fit h.chart le _ 56) m) (by decide)
    refine ⟨_,d,m,fun x p => ?_⟩
    have l := p _ (f i).2
    have q := (t x p).1
    refine ⟨⟨l.left,r,?_⟩,fun j => ?_⟩
    · rw [l.mul_right h.toSystem.toAction q]
      exact (axis D).mul_mem l.mem q.mem
    · rw [h.toSystem.right l q r,(t x p).2,prod_insert out]
      rfl

end BabaiDiameter.TestingRows
