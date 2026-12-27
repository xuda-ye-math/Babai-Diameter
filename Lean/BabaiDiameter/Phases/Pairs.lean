import BabaiDiameter.Phases.Arithmetic

/-! Group identities for admissible pairs in the local block stabilizer. -/
set_option autoImplicit false
namespace BabaiDiameter.Phases
open Matrix Diagonal Blocks
open scoped ComplexConjugate commutatorElement
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s δ ε : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L : Subgroup G} {π : G → Equiv.Perm J}
  {A B U : Matrix I I ℂ} {x y z : G} {a b : ℂ} {n : ℕ}
variable {χ : J → G → ℂˣ}

structure Pair (V : BallSystem G) (s Y : ℝ) (L : Subgroup G)
    (π : G → Equiv.Perm J) (x y : G) : Prop where
  left : Fixed V s Y π 80 x
  right : Fixed V s Y π 80 y
  mem : ⁅x,y⁆ ∈ L

namespace Pair
variable (p : Pair V s Y L π x y)
include p

theorem valid : Valid V s Y L π ⁅x,y⁆ := ⟨p.mem,x,y,p.left,p.right,rfl⟩

theorem swap : Pair V s Y L π y x := by
  refine ⟨p.right,p.left,?_⟩
  rw [← commutatorElement_inv]
  exact L.inv_mem p.mem

theorem central (h : Action V s Y L M e π) (r : Fixed V s Y π 80 z) :
    z * ⁅x,y⁆ = ⁅x,y⁆ * z :=
  h.centralizes (h.toChart.mono r.1 (by decide)) r.2 p.mem
    (h.toChart.mono (p.valid.short h) (by decide))

theorem conjugate (h : Action V s Y L M e π) (r : Fixed V s Y π 80 z) :
    ⁅z*x*z⁻¹,z*y*z⁻¹⁆ = ⁅x,y⁆ := by
  change ⁅MulAut.conj z x,MulAut.conj z y⁆ = _
  rw [← map_commutatorElement,MulAut.conj_apply,p.central h r,mul_inv_cancel_right]

theorem mul_left (h : Action V s Y L M e π) (q : Pair V s Y L π z y) :
    ⁅x*z,y⁆ = ⁅z,y⁆ * ⁅x,y⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul,q.central h p.left,mul_inv_cancel_right]

theorem mul_right (h : Action V s Y L M e π) (q : Pair V s Y L π x z) :
    ⁅x,y*z⁆ = ⁅x,y⁆ * ⁅x,z⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj,mul_assoc ⁅x,y⁆ y,q.central h p.right,
    ← mul_assoc,mul_inv_cancel_right]

theorem inv_left (h : Action V s Y L M e π) : ⁅x⁻¹,y⁆ = ⁅y,x⁆ := by
  rw [commutatorElement_inv_left,mul_assoc,← p.swap.central h p.left,inv_mul_cancel_left]

end Pair

end BabaiDiameter.Phases
