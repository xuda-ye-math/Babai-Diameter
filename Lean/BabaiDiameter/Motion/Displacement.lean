import BabaiDiameter.Motion.Bounds
import BabaiDiameter.Motion.Scales

/-! Apply the two estimates on the displacement ball of exponent 32. -/
set_option autoImplicit false
namespace BabaiDiameter.Motion
open Matrix Real
variable {G : Type*} [Group G] [Fintype G] {v : G → ℝ} {n d : ℕ}
  {M : G → Matrix (Fin d) (Fin d) ℂ} {k X : ℝ}
  (h : Regime k X)
  (large : (10:ℝ)^104 ≤ n) (kn : 13*((n:ℝ)+4) ≤ k)
  (short : ModelAt v k X (radiusScale k X^40) M)
  (sim : Simultaneous (displacementBalls v) n (radiusScale k X^33))
include h large kn short sim

theorem iteration :
    Iteration (displacementBalls v) n (witnessDepth X) (radiusScale k X^33)
      (dispBall v (radiusScale k X^40)) (1/radiusScale k X^9) M := by
  have q : 0 < radiusScale k X := by linarith only [h.scale_large]
  refine ⟨large,by positivity,(displacementBalls v).mono (fit h kn),
    short.model,short.separated,fine h,?_,sim,?_⟩
  · rw [Fintype.card_fin]
    exact precise h kn short.small
  · rw [Fintype.card_fin]
    exact size h short.small

theorem displacement :
    Movement (dispBall v (radiusScale k X^32)) M := by
  let V := displacementBalls v
  have q : 2 ≤ radiusScale k X := by linarith only [h.scale_large]
  have p : 0 ≤ radiusScale k X^32 := pow_nonneg (by linarith only [q]) _
  have le : radiusScale k X^32 + radiusScale k X^32 ≤ radiusScale k X^33 := by
    rw [← two_mul,pow_succ' _ 32]
    exact mul_le_mul_of_nonneg_right q p
  apply (iteration h large kn short sim).movement
  · exact V.mono ((le_add_of_nonneg_right p).trans le)
  · exact fun _ hx _ hy => V.mono le (V.diff p p hx hy)

end BabaiDiameter.Motion
