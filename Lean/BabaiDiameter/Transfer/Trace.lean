import BabaiDiameter.Transfer.Reflection
import BabaiDiameter.Smoothing.Action

/-! The linear part of a trace increment pairs with a commutator, and
the remaining part is controlled by squared Hilbert-Schmidt distance. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real
variable {I : Type*} [Fintype I] [DecidableEq I] {P Q U : Matrix I I ℂ}

theorem projection_trace_change (p : IsStarProjection P) (q : IsStarProjection Q)
    (u : U.opNorm ≤ 1) :
    |(Q*U).trace.re - (P*U).trace.re| ≤
    2 * (Q-P).frobeniusNorm * (U*P-P*U).frobeniusNorm + (Q-P).frobeniusNorm^2 := by
  let L := Q-P
  let D := P*L-L*P
  let Z := 1-P-P
  have eq : L = P*D-D*P + Z*(L*L) := projection_identity p q
  have err : ‖(Z * (L*L) * U).trace‖ ≤ L.frobeniusNorm ^ 2 := by
    rw [trace_mul_cycle]
    apply (norm_trace_mul_le_traceNorm (opNorm_mul_le_one u (reflection_bound p)) _).trans
    rw [sq]
    exact traceNorm_mul_le_frobeniusNorm _ _
  have le : ‖((P*D-D*P)*U).trace‖ ≤ 2*L.frobeniusNorm*(U*P-P*U).frobeniusNorm := by
    rw [comm_trace]
    exact (norm_trace_mul_le_frobeniusNorm _ _).trans
      (mul_le_mul_of_nonneg_right (comm_frob_le p L) (frobeniusNorm_nonneg _))
  rw [← Complex.sub_re,← trace_sub,← Matrix.sub_mul]
  apply (Complex.abs_re_le_norm _).trans
  change ‖(L*U).trace‖ ≤ 2*L.frobeniusNorm*(U*P-P*U).frobeniusNorm + L.frobeniusNorm^2
  conv_lhs => rw [eq,Matrix.add_mul,trace_add]
  exact (norm_add_le _ _).trans (add_le_add le err)

namespace UnitaryAction
variable {G : Type*} [Group G] (U : UnitaryAction G I)

noncomputable def angle (P : Matrix I I ℂ) (x g : G) :=
  U.speed (U.turn g⁻¹ P) x

noncomputable def traceTest (P : Matrix I I ℂ) (x g : G) :=
  (U.turn g⁻¹ P * U.rep x).trace.re

theorem angle_eq (P : Matrix I I ℂ) (x g : G) :
    U.angle P x g = U.speed P (g*x*g⁻¹) := by rw [angle,U.speed_turn,inv_inv]

theorem traceTest_eq (P : Matrix I I ℂ) (x g : G) :
    U.traceTest P x g = (P * U.rep (g*x*g⁻¹)).trace.re := by
  rw [traceTest,← U.turn_trace g (U.turn g⁻¹ P * U.rep x),U.turn_product,← U.turn_mul,
    mul_inv_cancel,U.turn_one,turn,map_mul,map_mul,U.rep_inv]

theorem turn_difference (P : Matrix I I ℂ) (s g : G) :
    (U.turn (s*g)⁻¹ P - U.turn g⁻¹ P).frobeniusNorm = U.speed P s := by
  rw [_root_.mul_inv_rev,U.turn_mul,← U.turn_sub,U.turn_frob,← U.speed_inv P s,speed]

theorem angle_step (P : Matrix I I ℂ) (x g s : G) :
    U.angle P x g ≤ U.angle P x (s*g) + 2 * U.speed P s := by
  have le := U.speed_triangle (U.turn g⁻¹ P) (U.turn (s*g)⁻¹ P) x
  rwa [frobeniusNorm_sub_comm,U.turn_difference] at le

theorem trace_step (p : IsStarProjection P) (x g s : G) :
    |U.traceTest P x (s*g) - U.traceTest P x g| ≤
      2 * U.speed P s * U.angle P x g + U.speed P s ^ 2 := by
  have le := projection_trace_change (p.isometry_conj (U.iso g⁻¹))
    (p.isometry_conj (U.iso (s*g)⁻¹)) (opNorm_le_one_of_unitary (U.unitary x))
  unfold traceTest
  rw [angle,U.speed_comm _ x,← U.turn_difference P s g]
  exact le

end UnitaryAction
end BabaiDiameter
