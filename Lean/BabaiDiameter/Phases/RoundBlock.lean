import BabaiDiameter.Phases.Compare
import BabaiDiameter.Phases.Determinant

/-! The determinant constraint on a block gives a nearby root with that block's order. -/
set_option autoImplicit false
namespace BabaiDiameter.Phases
open Matrix Diagonal Blocks
open scoped ComplexConjugate commutatorElement
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s δ ε : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L : Subgroup G} {π : G → Equiv.Perm J}
  {A B U : Matrix I I ℂ} {x y z : G} {a b : ℂ} {n : ℕ}
variable [DecidableEq J] {j : J}

theorem round_product [Nonempty I] (p : A ∈ unitaryGroup I ℂ) (q : B ∈ unitaryGroup I ℂ)
    (v : ‖a‖ = 1) (cl : (A*B - a • (B*A)).opNorm ≤ δ) :
    ∃ r : ℂ, r^(Fintype.card I) = 1 ∧ ‖r-a‖ ≤ 2*δ := by
  have b : (B*A)ᴴ ∈ unitaryGroup I ℂ := Unitary.star_mem (mul_mem q p)
  have t : B*A*(B*A)ᴴ = 1 := (show B*A ∈ unitaryGroup I ℂ from mul_mem q p).2
  apply torsion (mul_mem (mul_mem p q) b) v
  · rw [det_mul,det_mul,mul_comm (det A),← det_mul,← det_mul,t,det_one]
  · rw [← opNorm_mul_unitary _ b,Matrix.sub_mul,Matrix.smul_mul,t] at cl
    exact cl

variable {w : J → ℂ} (h : Action V s Y L M e π)
include h

theorem round_block (p : Fixed V s Y π 80 x) (q : Fixed V s Y π 80 y)
    (u : ∀ j, ‖w j‖ = 1) (cl : (M ⁅x,y⁆ - diagonal (w ∘ e)).opNorm ≤ tiny Y 180)
    (j : J) : ∃ r : ℂ, r^(dim e j) = 1 ∧ ‖r-w j‖ ≤ tiny Y 150 := by
  have t : Nonempty (Fiber e j) := Fintype.card_pos_iff.mp (dim_pos h.onto j)
  obtain ⟨r,a,d⟩ := round_product (part_unit _ _ _) (part_unit _ _ _) (u j)
    (compare h p q u cl j)
  refine ⟨r,a,d.trans ?_⟩
  linarith only [tiny_le h.toChart.one (by decide : 160 ≤ 180),
    absorb h.toChart.one (show (8:ℝ) ≤ Y by linarith only [h.large]) (by decide : 150 < 160)]

end BabaiDiameter.Phases
