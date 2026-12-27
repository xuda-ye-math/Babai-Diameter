import BabaiDiameter.Phases.Pairs

/-! Exact phase calculus on admissible commutator pairs. -/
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

theorem swap (p : Pair V s Y L π x y) (j : J) : χ j ⁅y,x⁆ = (χ j ⁅x,y⁆)⁻¹ := by
  rw [← commutatorElement_inv]
  exact h.inv p.valid (by rw [commutatorElement_inv]; exact p.swap.valid) j

theorem left (p : Pair V s Y L π x z) (q : Pair V s Y L π y z)
    (r : Fixed V s Y π 80 (x*y)) (j : J) :
    χ j ⁅x*y,z⁆ = χ j ⁅x,z⁆ * χ j ⁅y,z⁆ := by
  have a := p.mul_left h.toAction q
  have b : Pair V s Y L π (x*y) z :=
    ⟨r,p.right,by rw [a]; exact L.mul_mem q.mem p.mem⟩
  rw [a,mul_comm (χ j ⁅x,z⁆)]
  exact h.mul q.valid p.valid (by rw [← a]; exact b.valid) j

theorem right (p : Pair V s Y L π x y) (q : Pair V s Y L π x z)
    (r : Fixed V s Y π 80 (y*z)) (j : J) :
    χ j ⁅x,y*z⁆ = χ j ⁅x,y⁆ * χ j ⁅x,z⁆ := by
  have a := p.mul_right h.toAction q
  have b : Pair V s Y L π x (y*z) :=
    ⟨p.left,r,by rw [a]; exact L.mul_mem p.mem q.mem⟩
  rw [a]
  exact h.mul p.valid q.valid (by rw [← a]; exact b.valid) j

theorem difference (p : Pair V s Y L π x z) (q : Pair V s Y L π y z)
    (r : Fixed V s Y π 80 (x*y⁻¹)) (j : J) :
    χ j ⁅x*y⁻¹,z⁆ = χ j ⁅x,z⁆ * (χ j ⁅y,z⁆)⁻¹ := by
  have b : Pair V s Y L π y⁻¹ z :=
    ⟨q.left.inv h.toAction (by decide),q.right,by rw [q.inv_left h.toAction]; exact q.swap.mem⟩
  rw [h.left p b r,q.inv_left h.toAction,h.swap q]

theorem commute (p : Pair V s Y L π x y) : x*y = y*x ↔ ∀ j, χ j ⁅x,y⁆ = 1 :=
  commutatorElement_eq_one_iff_mul_comm.symm.trans (h.detects p.valid)

theorem relation (p : Pair V s Y L π x y) (j : J) :
    (part e j (M x)*part e j (M y) - value χ ⁅x,y⁆ j •
      (part e j (M y)*part e j (M x))).opNorm ≤ tiny Y 120 := by
  have t := h.toAction.toChart
  apply (compare h.toAction p.left p.right (h.unit _) (h.close _ p.valid) j).trans
  linarith only [tiny_le t.one (by decide : 140 ≤ 160),
    absorb t.one (show (4:ℝ) ≤ Y by linarith only [h.large]) (by decide : 120 < 140)]

end System

end BabaiDiameter.Phases
