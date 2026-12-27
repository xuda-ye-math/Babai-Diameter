import BabaiDiameter.Phases.Column

/-! A phase record controls the squared displacement of its commutator. -/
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

theorem System.support (h : System V s Y L M e π χ)
    (p : Valid V s Y L π x) (P : J → Prop) (fix : ∀ j, ¬P j → χ j x = 1) :
    (M x - 1).frobeniusNorm^2 ≤ 4*Blocks.weight e P + tiny Y 20 := by
  have f := h.toAction.toChart
  apply localized f (f.unit (p.short h.toAction) (by decide)) (one_mem _)
  intro i k n
  have c := (norm_apply_le_opNorm _ i k).trans
    ((h.close x p).trans (tiny_le f.one (by decide : 50 ≤ 140)))
  have eq : diagonal (value χ x ∘ e) i k = (1 : Matrix I I ℂ) i k := by
    by_cases a : i = k
    · subst i
      rw [diagonal_apply_eq,Function.comp_apply,value,fix _ n,Units.val_one,Matrix.one_apply_eq]
    · rw [diagonal_apply_ne _ a,Matrix.one_apply_ne a]
  rwa [Matrix.sub_apply,eq,← Matrix.sub_apply] at c

theorem System.test_support (h : System V s Y L M e π χ) (p : Pair V s Y L π x z)
    (q : Pair V s Y L π y z) (r : Fixed V s Y π 80 (x*y⁻¹)) (P : J → Prop)
    (fix : ∀ j, ¬P j → χ j ⁅x,z⁆ = χ j ⁅y,z⁆)
    (ne : χ j ⁅x,z⁆ ≠ χ j ⁅y,z⁆) :
    ⁅x*y⁻¹,z⁆ ≠ 1 ∧ (M ⁅x*y⁻¹,z⁆ - 1).frobeniusNorm^2 ≤ 4*Blocks.weight e P + tiny Y 20 := by
  have d : Pair V s Y L π y⁻¹ z :=
    ⟨q.left.inv h.toAction (by decide),q.right,by rw [q.inv_left h.toAction]; exact q.swap.mem⟩
  have t : Pair V s Y L π (x*y⁻¹) z :=
    ⟨r,p.right,by rw [p.mul_left h.toAction d]; exact L.mul_mem d.mem p.mem⟩
  constructor
  · intro one
    have c := (h.detects t.valid).mp one j
    rw [h.difference p q r,mul_inv_eq_one] at c
    exact ne c
  · apply h.support t.valid
    intro k nk
    rw [h.difference p q r,fix _ nk,mul_inv_cancel]

end BabaiDiameter.Phases
