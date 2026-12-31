import BabaiDiameter.LogLog.BridgeContractScales

/-! Ordinary Taylor control in the small-entropy regime. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Scale
variable (N : Scale)

theorem low_root {f : ℝ} (h : f ≤ N.R^4) : √f ≤ N.R^2 := by
  apply sqrt_le_iff.mpr
  rw [← pow_mul]
  exact ⟨sq_nonneg _,h⟩

theorem low_error {f : ℝ} (h : f ≤ N.R^4) : √f/N.R^80 ≤ 1/N.R^8 := by
  apply (div_le_div_of_nonneg_right (N.low_root h) (pow_nonneg N.Rp.le _)).trans
  rw [div_le_div_iff₀ (pow_pos N.Rp _) (pow_pos N.Rp _),one_mul,← pow_add]
  exact pow_le_pow_right₀ N.R1 (by decide)

theorem low_taylor {f r y : ℝ} (large : N.J ≤ f) (h : f ≤ N.R^4)
    (hi : r ≤ N.R^(0.335:ℝ)) (yp : 0 ≤ y) (ys : y ≤ 2*r) :
    y^2 * (√N.J/N.R^1148) ≤ r/N.R^8 := by
  have a : y^2 ≤ 4*N.R*r := by
    have p : 0 ≤ r := by linarith only [yp,ys]
    linarith only [pow_le_pow_left₀ yp ys 2,mul_le_mul_of_nonneg_right (N.radius_R hi) p]
  have g : 4*N.R*N.R^2*N.R^8 ≤ N.R^1148 := by
    rw [mul_assoc 4,← pow_succ',mul_assoc 4,← pow_add]
    exact (mul_le_mul_of_nonneg_right (by linarith only [N.R_large] : 4 ≤ N.R)
      (pow_nonneg N.Rp.le _)).trans (by rw [←pow_succ']; exact pow_le_pow_right₀ N.R1 (by decide))
  rw [←mul_div_assoc,div_le_div_iff₀ (pow_pos N.Rp _) (pow_pos N.Rp _)]
  have e := mul_le_mul a (N.low_root (large.trans h)) (sqrt_nonneg _)
    ((sq_nonneg _).trans a)
  linarith only [mul_le_mul_of_nonneg_right e (pow_nonneg N.Rp.le 8),
    mul_le_mul_of_nonneg_left g (by linarith only [yp,ys] : 0 ≤ r)]

end Scale

namespace Contract
variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v w z : E d} {L M : List (Step G d)}
  {f r : ℝ}

theorem low_increment (p : Path N U v w L) (lp : pathCost L ≤ N.allowance)
    (large : N.J ≤ f) (h : f ≤ N.R^4) (rp : 0 < r) (hi : r ≤ N.R^(0.335:ℝ))
    (g : G) (bd : ‖δ U v g‖ ≤ 2*r) :
    ‖δ U w g - forward (L.map Step.data) (δ U v g)‖ ≤ 2*(r/N.R^8) := by
  have a := p.increment_error lp (N.radius_double rp hi) g bd
  have b := p.taylor_le lp (δ U v g) (bd.trans (N.radius_square (N.radius_double rp hi)))
  have k : 2*r/N.R^95 ≤ r/N.R^8 := by
    rw [mul_div_assoc]
    exact N.room_gain (by decide) (by linarith only [N.R_large]) rp.le
  apply (norm_sub_le_norm_sub_add_norm_sub _ (applyPath L (δ U v g)) _).trans
  exact (add_le_add (a.trans k) (b.trans (N.low_taylor large h hi (norm_nonneg _) bd))).trans_eq
    (by ring)

end Contract

end BabaiDiameter.LogLog.Bridge
