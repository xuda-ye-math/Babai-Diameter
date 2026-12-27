import BabaiDiameter.Local.Obstruction
import BabaiDiameter.Dimension.Models
import BabaiDiameter.Reduction.Moments

/-! Applying the local obstruction to a rescaled family of displacement balls. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real Finset
universe u
variable {G : Type u} [Group G] {b r t : ℝ}

noncomputable def BallSystem.dilate (V : BallSystem G) (hb : 0 ≤ b) : BallSystem G where
  sets := fun r => V.sets (r*b)
  one := fun hr => V.one (mul_nonneg hr hb)
  inv := fun hx => V.inv hx
  mono := fun le => V.mono (mul_le_mul_of_nonneg_right le hb)
  mul := by
    intro r t x y hr ht hx hy
    rw [add_mul]
    exact V.mul (mul_nonneg hr hb) (mul_nonneg ht hb) hx hy

variable [Fintype G] {v : G → ℝ}

theorem disp_mono (le : r ≤ t) : dispBall v r ⊆ dispBall v t :=
  (displacementBalls v).mono le

theorem disp_card (v : G → ℝ) (hp : 0 ≤ r) : 0 < ((dispBall v r).card:ℝ) :=
  Nat.cast_pos.mpr ((displacementBalls v).positive hp)

theorem disp_log (v : G → ℝ) (hp : 0 ≤ r) (le : r ≤ t) :
    log ((dispBall v r).card:ℝ) ≤ log ((dispBall v t).card:ℝ) :=
  log_le_log (disp_card v hp) (Nat.cast_le.mpr (card_le_card (disp_mono le)))

theorem Regime.precise (h : Regime r t) :
    1/radiusScale r t^9 ≤ exp (-(600*log t)) := by
  rw [exp_neg,← one_div]
  apply one_div_le_one_div_of_le (exp_pos _)
  rw [radiusScale,← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
  linarith only [h.parameter_bounds.1,h.log_pos]

end BabaiDiameter
