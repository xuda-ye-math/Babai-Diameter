import BabaiDiameter.Conclusion.Rescale

/-! Application to the short model on an arbitrary intermediate displacement radius. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real Finset
universe u
variable {G : Type u} [Group G] [Fintype G] {v : G → ℝ} {b k X c K W : ℝ}
  {d : ℕ} {M : G → Matrix (Fin d) (Fin d) ℂ}

theorem ModelAt.improve (m : ModelAt v k X (radiusScale k X^40) M)
    (h : Regime k X) (obstr : LocalObstruction.{u,0} c K)
    (large : K ≤ log X) (wide : K ≤ W) (ws : W ≤ 5*log X)
    (bp : 0 ≤ b) (fit : (log X)^6*b ≤ radiusScale k X^40)
    (growth : K*W*log X ≤ log ((dispBall v b).card:ℝ))
    (volume : log ((dispBall v ((log X)^6*b)).card:ℝ) ≤
      log ((dispBall v b).card:ℝ)+log ((dispBall v b).card:ℝ)/10^6)
    (central : SparseCentralizers (dispBall v ((log X)^6*b))
      (log ((dispBall v b).card:ℝ)/(K*W)))
    (gap : minCoeff M (dispBall v (2*b)) ≤ 1-c) :
    minCoeff M (dispBall v (2*b)) < exp (1-W) := by
  let V := (displacementBalls v).dilate bp
  have defn (r : ℝ) : V.sets r = dispBall v (r*b) := rfl
  have nn := mul_nonneg (show 0 ≤ (log X)^6 by positivity) bp
  have small : V.sets (log X^6) ⊆ dispBall v (radiusScale k X^40) := disp_mono fit
  have model := m.model.restrict small (V.one (by positivity)) (fun _ hx => V.inv hx) le_rfl
  apply obstr V large wide ws growth _ _ central model h.precise gap
  · rw [defn,one_mul,exp_log (disp_card v bp)]
  · exact (log_le_iff_le_exp (disp_card v nn)).mp volume

end BabaiDiameter
