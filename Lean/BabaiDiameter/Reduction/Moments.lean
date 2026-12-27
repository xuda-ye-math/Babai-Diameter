import BabaiDiameter.Analysis.SecondMoment
import BabaiDiameter.Reduction.Window

/-! The degree lower bound after the first improvement, and the contradiction
after the second one. Both statements use the original displacement balls. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real
namespace Critical
variable {G : Type*} [Group G] [Fintype G] {k X : ℝ} {S Ω : Finset G} {v : G → ℝ}
   {d : ℕ} {M : G → Matrix (Fin d) (Fin d) ℂ} {ε : ℝ}
   (h : Critical k X S v)
include h

theorem moment (localModel : LocalModel Ω ε M) {t : ℝ} (ht : 2 ≤ t)
    (dom : dispBall v t ⊆ Ω) :
    1 / (d:ℝ)^2 ≤ 1 / (S.card : ℝ) + (minCoeff M (dispBall v t) + ε)^2 := by
  have bound := localModel.ball_moment (displacementBalls v) zero_le_one
    (show 1+1 ≤ t by linarith) dom
  rw [Fintype.card_fin] at bound
  rw [h.first]
  exact bound

theorem improved_degree (localModel : LocalModel Ω ε M) {t : ℝ} (ht : 2 ≤ t)
    (dom : dispBall v t ⊆ Ω) (many : (log X)^24 ≤ (S.card : ℝ))
    (improve : minCoeff M (dispBall v t) ≤ 1 / (log X)^12)
    (accurate : ε ≤ 1 / (log X)^12) : (log X)^12 ≤ 3 * (d:ℝ) := by
  let : Nonempty (Fin d) := localModel.dimension
  have lp : 0 < log X := by linarith [h.log_large]
  exact moment_degree (Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr localModel.dimension))
    (by positivity) (by rw [← pow_mul]; exact many) (add_nonneg minCoeff_nonneg localModel.nonneg)
    improve accurate (h.moment localModel ht dom)

theorem coefficient_floor (localModel : LocalModel Ω ε M) (dom : dispBall v 2 ⊆ Ω)
    (small : (d : ℝ) ≤ X^3) (many : X^8 ≤ (S.card : ℝ))
    (accurate : ε ≤ 1 / X^4) :
    1 / X^4 < minCoeff M (dispBall v 2) := by
  let : Nonempty (Fin d) := localModel.dimension
  have big : 3 ≤ X := h.log_large.trans (log_le_self (by linarith [h.xpos]))
  by_contra! low
  exact gram_contradiction big many (Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr localModel.dimension))
    small (add_nonneg minCoeff_nonneg localModel.nonneg) low accurate
    (h.moment localModel le_rfl dom)

end Critical
end BabaiDiameter
