import BabaiDiameter.Diagonal.Gap

/-! A stable step in a decreasing sequence of finite relations. -/
set_option autoImplicit false
namespace BabaiDiameter.Blocks
open Matrix Diagonal
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}

omit [DecidableEq I] in
theorem stable (f : ℕ → I → Prop)
    (step : ∀ n i, f (n+1) i → f n i) :
    ∃ k ≤ Fintype.card I, ∀ i, f k i → f (k+1) i := by
  have down {k m : ℕ} (le : k ≤ m) {i : I} (h : f m i) : f k i := by
    induction le with
    | refl => exact h
    | step l ih => exact ih (step _ i h)
  by_contra! bad
  have t (k : Fin (Fintype.card I + 1)) := bad k.val (Nat.le_of_lt_succ k.isLt)
  choose x h n using t
  have sep (i j : Fin (Fintype.card I + 1)) (lt : i.val < j.val) : x i ≠ x j := by
    intro e
    apply n i
    rw [e]
    exact down lt (h j)
  have inj : Function.Injective x := by
    intro i j e
    rcases lt_trichotomy i.val j.val with l|t|r
    · exact (sep i j l e).elim
    · exact Fin.ext t
    · exact (sep j i r e.symm).elim
  have le := Fintype.card_le_of_injective x inj
  rw [Fintype.card_fin] at le
  exact Nat.not_succ_le_self _ le

end BabaiDiameter.Blocks
