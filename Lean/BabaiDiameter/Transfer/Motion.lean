import BabaiDiameter.Transfer.Trace
import BabaiDiameter.Models.Action

/-! Trace of a unitary on a projection and its movement on that range. -/
set_option autoImplicit false
namespace BabaiDiameter.UnitaryAction
open Matrix Real
open scoped Matrix.Norms.L2Operator
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I] (U : UnitaryAction G I)
  {P : Matrix I I ℂ}

noncomputable def movementSq (P : Matrix I I ℂ) (x : G) :=
  (U.rep x * P - P).frobeniusNorm ^ 2

theorem motion_pos (P : Matrix I I ℂ) (x : G) : 0 ≤ U.motion P x := norm_nonneg _

theorem motion_op (P : Matrix I I ℂ) (x : G) :
    U.motion P x = (U.rep x * P - P).opNorm := by
  rw [motion,defect,shift,one_smul,Matrix.sub_mul,Matrix.one_mul,opNorm_eq_norm]

theorem motion_other (p : IsStarProjection P) (x : G) :
    (P * U.rep x - P).opNorm = U.motion P x := by
  rw [← opNorm_conjTranspose,conjTranspose_sub,conjTranspose_mul,
    p.conjTranspose_eq,← U.rep_inv,← U.motion_op,U.motion_inv]

theorem movement_range (p : IsStarProjection P) (x : G) :
    U.movementSq P x = 2 * ((P.rank:ℝ) - (P * U.rep x).trace.re) := by
  rw [movementSq,frobeniusNorm_sub_comm,hs_sub_sq,frobeniusNorm_isometry_mul (U.iso _),
    projection_rank_sq p,hs,p.conjTranspose_eq,← Matrix.mul_assoc,
    trace_mul_cycle,p.mul_self]
  ring

theorem motion_sq_le (P : Matrix I I ℂ) (x : G) :
    U.motion P x ^ 2 ≤ U.movementSq P x := by
  rw [U.motion_op]
  exact pow_le_pow_left₀ (opNorm_nonneg _) (opNorm_le_frobeniusNorm _) _

theorem movement_le (p : IsStarProjection P) (x : G) :
    U.movementSq P x ≤ U.motion P x ^ 2 * P.rank := by
  have eq : (U.rep x * P - P) * P = U.rep x * P - P := by
    rw [Matrix.sub_mul,Matrix.mul_assoc,p.mul_self]
  have le := frobeniusNorm_mul_le_opNorm_mul (U.rep x * P - P) P
  rw [eq,← U.motion_op] at le
  exact (pow_le_pow_left₀ (frobeniusNorm_nonneg _) le 2).trans_eq
    (by rw [mul_pow,projection_rank_sq p])

theorem motion_endpoint (p : IsStarProjection P) (x : G) (τ : Law G) {b : ℝ}
    (le : |τ.ex (U.traceTest P x) - U.traceTest P x 1| ≤ b) :
    (τ.ex fun g => U.motion P (g*x*g⁻¹) ^ 2) ≤ U.motion P x ^ 2 * P.rank + 2*b := by
  have eq : (τ.ex fun g => U.movementSq P (g*x*g⁻¹)) =
      2 * ((P.rank:ℝ) - τ.ex (U.traceTest P x)) := by
    conv_rhs => rw [← Law.ex_const τ (P.rank:ℝ),← Law.ex_sub,← Law.ex_const_mul]
    exact τ.ex_congr fun g => by rw [U.movement_range p,U.traceTest_eq]
  have low := (abs_le.mp le).1
  rw [U.traceTest_eq P x 1,one_mul,inv_one,mul_one] at low
  have origin := U.movement_le p x
  rw [U.movement_range p] at origin
  exact (τ.ex_mono fun _ => U.motion_sq_le P _).trans (by linarith only [origin,low,eq])

end BabaiDiameter.UnitaryAction
