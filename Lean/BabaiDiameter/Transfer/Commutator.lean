import BabaiDiameter.Transfer.Motion
import BabaiDiameter.Smoothing.Regular

/-! The projected displacement of a commutator is small if the two input
unitaries nearly fix the range of the projection. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real
open scoped commutatorElement
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {P : Matrix G G ℂ} {t : ℝ}

theorem jump_mul (v : G → ℝ) (x y : G) :
    jump v (x*y) = jump v x + (regularAction G).rep x *ᵥ jump v y := by
  rw [jump,increment_product,jump,jump,regular_rotate]
  funext z
  simp [complexVector]

theorem commutator_increment (v : G → ℝ) (P : Matrix G G ℂ) (x y : G) :
    let U := (regularAction G).rep
    let z := ⁅x,y⁆
    P *ᵥ jump v z =
      (P * U x - P * U z) *ᵥ jump v y - (P * U (z*y) - P) *ᵥ jump v x := by
  let z := ⁅x,y⁆
  have eq : x*y = z*y*x := by
    unfold z
    rw [commutatorElement_def,inv_mul_cancel_right,inv_mul_cancel_right]
  have h := congrArg (fun g => P *ᵥ jump v g) eq
  dsimp only at h ⊢
  rw [jump_mul v x y,jump_mul v (z*y) x,jump_mul v z y] at h
  simp only [mulVec_add,mulVec_mulVec] at h
  simp only [sub_mulVec]
  change P *ᵥ jump v z = _
  rw [show P *ᵥ jump v z =
      P *ᵥ jump v x + (P*(regularAction G).rep x) *ᵥ jump v y -
      (P*(regularAction G).rep z) *ᵥ jump v y -
      (P*(regularAction G).rep (z*y)) *ᵥ jump v x by rw [h]; abel]
  unfold z
  abel

omit [Fintype G] [DecidableEq G] in
theorem motion_comm {I : Type*} [Fintype I] [DecidableEq I] (U : UnitaryAction G I)
    (P : Matrix I I ℂ) (x y : G) :
    U.motion P ⁅x,y⁆ ≤ 2 * (U.motion P x + U.motion P y) := by
  rw [commutatorElement_def]
  apply (U.motion_mul _ _ _).trans
  rw [U.motion_inv]
  have h := U.motion_mul P (x*y) x⁻¹
  rw [U.motion_inv] at h
  linarith only [h,U.motion_mul P x y]

theorem projected_commutator (v : G → ℝ) (p : IsStarProjection P) {x y : G}
    (px : (regularAction G).motion P x ≤ t) (py : (regularAction G).motion P y ≤ t) :
    l2Norm (P *ᵥ jump v ⁅x,y⁆) ≤ 5*t * (displacement v x + displacement v y) := by
  let U := regularAction G
  let z := ⁅x,y⁆
  have u : U.motion P z ≤ 4*t := by
    unfold z U
    linarith only [px,py,motion_comm (regularAction G) P x y]
  have a : (P * U.rep x - P * U.rep z).opNorm ≤ 5*t := by
    have le := opNorm_sub_le_add_sub (P * U.rep x) P (P * U.rep z)
    rw [opNorm_sub_comm P (P * U.rep z),U.motion_other p,U.motion_other p] at le
    change U.motion P x ≤ t at px
    linarith only [le,px,u]
  have b : (P * U.rep (z*y) - P).opNorm ≤ 5*t := by
    rw [U.motion_other p]
    apply (U.motion_mul P z y).trans
    exact (add_le_add u py).trans_eq (by ring)
  rw [commutator_increment]
  apply (l2Norm_sub_le _ _).trans
  exact (add_le_add (l2Norm_mulVec_le_of_opNorm_le a (jump v y))
    (l2Norm_mulVec_le_of_opNorm_le b (jump v x))).trans_eq (by rw [jump_norm,jump_norm]; ring)

theorem projected_square (v : G → ℝ) (p : IsStarProjection P) {x y : G}
    (px : (regularAction G).motion P x ≤ t) (py : (regularAction G).motion P y ≤ t) :
    l2Norm (P *ᵥ jump v ⁅x,y⁆)^2 ≤
      50*t^2 * (displacement v x^2 + displacement v y^2) := by
  apply (pow_le_pow_left₀ (l2Norm_nonneg _) (projected_commutator v p px py) 2).trans
  linarith only [sq_nonneg (t * (displacement v x - displacement v y))]

end BabaiDiameter
