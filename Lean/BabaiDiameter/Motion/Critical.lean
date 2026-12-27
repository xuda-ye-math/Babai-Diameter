import BabaiDiameter.Motion.Kappa
import BabaiDiameter.Motion.Displacement
import BabaiDiameter.Conclusion.Rescale

/-! The displacement hypothesis for the first centralizer estimate. -/
set_option autoImplicit false
set_option maxRecDepth 4096
namespace BabaiDiameter
open Real Matrix Motion
variable {G : Type*} [Group G] [Fintype G] {v : G → ℝ} {n d : ℕ} {S : Finset G}
  {M : G → Matrix (Fin d) (Fin d) ℂ} {k X : ℝ}

structure FirstMovement (M : G → Matrix (Fin d) (Fin d) ℂ) (v : G → ℝ) (k X : ℝ) : Prop where
  gap : minCoeff M (dispBall v (radiusScale k X^32)) ≤ 1-gapMargin
  move : ∀ y ∈ dispBall v (radiusScale k X^32), y ≠ 1 →
    kappa d ≤ (M y-1).frobeniusNorm^2

theorem Critical.first_movement [IsSimpleGroup G] (h : Critical k X S v)
    (huge : 10^460 ≤ k) (large : (10:ℝ)^104 ≤ n) (kn : 13*((n:ℝ)+4) ≤ k)
    (short : ModelAt v k X (radiusScale k X^40) M)
    (dim : (d:ℝ)*(k*log X) ≤ 300001*log (S.card:ℝ)*allowance X)
    (sim : Simultaneous (displacementBalls v) n (radiusScale k X^33)) :
    FirstMovement M v k X := by
  have mv := Motion.displacement h.regime large kn short sim
  refine ⟨mv.gap,fun y hy ny => ?_⟩
  have hi := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 132 ≤ 460)).trans huge
  have big := huge.trans ((le_mul_of_one_le_right (by linarith only [hi] : 0 ≤ k)
    (by linarith only [h.regime.log_high] : 1 ≤ log X)).trans (h.initial_scale hi))
  have dp : (1:ℝ) ≤ d := by exact_mod_cast short.pos
  have lo := threshold dp (h.dimension_le_letters hi dim) big
  have up := disp_log v zero_le_one (one_le_pow₀ h.radius_exceeds.le (n:=32))
  rw [← h.first] at up
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [← pow_mul]
  exact le_of_mul_le_mul_left (lo.trans (up.trans (mv.move _ hy ny))) (by positivity)

end BabaiDiameter
