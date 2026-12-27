import BabaiDiameter.Phases.Unique

/-! Exact multiplication and inverses for group elements with defined phases. -/
set_option autoImplicit false
namespace BabaiDiameter.Phases
open Matrix Diagonal Blocks
open scoped ComplexConjugate commutatorElement
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s δ ε : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L : Subgroup G} {π : G → Equiv.Perm J}
  {A B U : Matrix I I ℂ} {x y z : G} {a b : ℂ} {n : ℕ}
variable [DecidableEq J] {j : J}
variable {χ : J → G → ℂˣ}

namespace System
variable (h : System V s Y L M e π χ)
include h

theorem mul (p : Valid V s Y L π x) (q : Valid V s Y L π y)
    (t : Valid V s Y L π (x*y)) (j : J) : χ j (x*y) = χ j x * χ j y := by
  have f := h.toAction.toChart
  have a := p.short h.toAction
  have b := q.short h.toAction
  have c := (opNorm_mul_sub_mul_le (opNorm_le_one_of_unitary (h.unit_diag x))
    (opNorm_le_one_of_unitary (f.unit b (by decide)))).trans (add_le_add (h.close _ p) (h.close _ q))
  have d := (opNorm_sub_le_add_sub _ _ _).trans
    (add_le_add (f.approx a b (by decide) (by decide)) c)
  rw [diagonal_mul_diagonal] at d
  apply Units.ext
  apply h.equality (v:=fun i => value χ x i * value χ y i) t
  · intro i
    rw [mul_pow,h.root,h.root,mul_one]
  · apply d.trans
    linarith only [tiny_le f.one (by decide : 140 ≤ 1000),
      absorb f.one (show (3:ℝ) ≤ Y by linarith only [h.large]) (by decide : 110 < 140)]

theorem inv (p : Valid V s Y L π x) (q : Valid V s Y L π x⁻¹) (j : J) :
    χ j x⁻¹ = (χ j x)⁻¹ := by
  have a := h.mul p q (by rw [mul_inv_cancel]; exact h.valid_one) j
  rw [mul_inv_cancel,h.identity] at a
  exact eq_inv_of_mul_eq_one_right a.symm

theorem detects (p : Valid V s Y L π x) : x = 1 ↔ ∀ j, χ j x = 1 := by
  refine ⟨fun b j => b ▸ h.identity j,fun t => ?_⟩
  have f := h.toAction.toChart
  have m := h.close x p
  have o : value χ x ∘ e = fun _ => 1 := by
    funext i
    simp only [value,Function.comp_apply,t,Units.val_one]
  rw [o,diagonal_one] at m
  by_contra ne
  have b := f.sep _ (f.mono (p.short h.toAction) (by decide)) ne 1 norm_one
  rw [one_smul] at b
  have cost := (tiny_one f.one (by decide : 0 < 140)).trans
    (one_div_le_one_div_of_le (by norm_num) h.large)
  linarith only [b,m,cost]

end System

end BabaiDiameter.Phases
