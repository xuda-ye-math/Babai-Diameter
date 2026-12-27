import BabaiDiameter.Diagonal.Basis

/-! A cut separating two values of a complex function on a finite set. -/
set_option autoImplicit false
namespace BabaiDiameter.Diagonal
open Matrix
open scoped ComplexConjugate
variable {I J K α : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {a b D τ ε : ℝ}

omit [DecidableEq I] in
theorem gap (d : I → ℂ) (nn : 0 ≤ τ) {i j : I}
    (far : (Fintype.card I:ℝ)*τ < ‖d i - d j‖) :
    ∃ p : I → Prop, p i ∧ ¬p j ∧ ∀ x y, p x → ¬p y → τ < ‖d x - d y‖ := by
  let n := Fintype.card I
  let r := fun x => ‖d i - d x‖
  by_contra! no
  have ann (k : Fin (n+1)) :
      ∃ y, k.val*τ < r y ∧ r y ≤ ((k.val:ℝ)+1)*τ := by
    have lo : r i ≤ k.val*τ := by simp only [r,sub_self,norm_zero]; positivity
    have hi : k.val*τ < r j :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (Nat.le_of_lt_succ k.isLt)) nn) far
    obtain ⟨x,y,hx,hy,b⟩ := no (fun x => r x ≤ k.val*τ) lo hi.not_ge
    refine ⟨y,lt_of_not_ge hy,?_⟩
    rw [add_mul,one_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (d x) _).trans (add_le_add hx b)
  choose f h using ann
  have sep (u v : Fin (n+1)) (lt : u.val < v.val) : f u ≠ f v := by
    intro eq
    have le : (u.val:ℝ) + 1 ≤ v.val := by exact_mod_cast Nat.succ_le_of_lt lt
    have a := (h u).2
    rw [eq] at a
    exact (h v).1.not_ge (a.trans (mul_le_mul_of_nonneg_right le nn))
  have inj : Function.Injective f := by
    intro u v e
    rcases lt_trichotomy u.val v.val with l|h|r
    · exact (sep u v l e).elim
    · exact Fin.ext h
    · exact (sep v u r e.symm).elim
  have large := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin] at large
  exact Nat.not_succ_le_self _ large

end BabaiDiameter.Diagonal
