import BabaiDiameter.Phases.Product

/-! From a scalar estimate on a commutator to an approximate commutation relation on each block. -/
set_option autoImplicit false
namespace BabaiDiameter.Phases
open Matrix Diagonal Blocks
open scoped ComplexConjugate commutatorElement
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s δ ε : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L : Subgroup G} {π : G → Equiv.Perm J}
  {A B U : Matrix I I ℂ} {x y z : G} {a b : ℂ} {n : ℕ}
variable [DecidableEq J] {j : J}

variable {w : J → ℂ}

omit [DecidableEq J] in
theorem corner_scale (e : I → J) (j : J) (A : Matrix I I ℂ) (w : J → ℂ) :
    corner e j (diagonal (w ∘ e)*A) = w j • corner e j A := by
  ext i k
  change (diagonal (w ∘ e)*A) i.val k.val = w j * A i.val k.val
  rw [diagonal_mul,Function.comp_apply,i.property]

variable (h : Action V s Y L M e π)
include h

theorem compare (p : Fixed V s Y π 80 x) (q : Fixed V s Y π 80 y) (u : ∀ j, ‖w j‖ = 1)
    (cl : (M ⁅x,y⁆ - diagonal (w ∘ e)).opNorm ≤ δ) (j : J) :
    (part e j (M x)*part e j (M y) - w j • (part e j (M y)*part e j (M x))).opNorm ≤
      3*tiny Y 160 + δ := by
  have f := h.toChart
  have r := f.mul q.1 p.1 (l:=81) (by decide) (by decide)
  have c := f.bracket p.1 q.1 (l:=81) (by decide) (by decide)
  have b := f.approx c r (by decide) (by decide)
  rw [show ⁅x,y⁆ * (y*x) = x*y by rw [commutatorElement_def]; group] at b
  have d : (M ⁅x,y⁆ * M (y*x) - diagonal (w ∘ e)*M (y*x)).opNorm ≤ δ := by
    rw [← Matrix.sub_mul,opNorm_mul_unitary _ (f.unit r (by decide))]
    exact cl
  have a := (corner_bound e j _ _).trans ((opNorm_sub_le_add_sub _ _ _).trans (add_le_add b d))
  rw [corner_scale] at a
  have l := (opNorm_sub_le_add_sub _ _ _).trans
    (add_le_add (part_product h p q (by decide) (by decide) j) a)
  refine ((opNorm_sub_le_add_sub _ _ _).trans (add_le_add l (show _ ≤ tiny Y 160 from ?_))).trans ?_
  · rw [← smul_sub,opNorm_smul,u,one_mul,opNorm_sub_comm]
    exact part_product h q p (by decide) (by decide) j
  · linarith only [tiny_le f.one (by decide : 160 ≤ 1000)]

end BabaiDiameter.Phases
