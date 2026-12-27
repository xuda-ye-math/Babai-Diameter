import BabaiDiameter.Centralizers.Rescaled

/-! Slow growth on the ball used to rule out small classes. -/
set_option autoImplicit false
namespace BabaiDiameter.Centralizers
open Matrix Real Natural ShortClass Motion
variable {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G]
  {k X : ℝ} {S : Finset G} {v : G → ℝ}

variable (h : Critical k X S v)
include h

theorem big (large : 10^132 ≤ k) : 100 ≤ volume (neighbourhood h) 1 := by
  apply le_trans _ (lower h)
  have lp := h.regime.log_high
  linarith only [h.initial_scale large,lp,mul_le_mul_of_nonneg_right large h.regime.log_pos.le]

theorem cap : volume (neighbourhood h) (X^10) ≤ volume (neighbourhood h) 1 * log X := by
  have pos := h.regime.positive
  have p := h.radius_exceeds
  rw [volume,sets]
  have eq : allowance X ≤ log X := by simpa using h.regime.allowance_bound (n:=1) (by decide)
  exact (disp_log _ (by positivity) (tenth_fit h)).trans
    ((h.ball_growth (by norm_num : 30 ≤ 1000)).trans
    (mul_le_mul (lower h) eq (zero_le_one.trans h.regime.allowance_one)
      (h.optimal.1.positive.le.trans (lower h))))

omit [IsSimpleGroup G] in
theorem outer {g : G} (mem : g ∈ (neighbourhood h).sets (X^10)) :
    g ∈ dispBall v (radiusScale k X^30) :=
  disp_mono (tenth_fit h) mem


end BabaiDiameter.Centralizers
