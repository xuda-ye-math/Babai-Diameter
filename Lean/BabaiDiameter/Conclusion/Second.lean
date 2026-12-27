import BabaiDiameter.Conclusion.First

/-! The second application contradicts the coefficient floor of the initial generating set. -/
set_option autoImplicit false
namespace BabaiDiameter.Critical
open Matrix Real
universe u
variable {G : Type u} [Group G] [Fintype G] [IsSimpleGroup G] {k X K c : ℝ}
  {S : Finset G} {v : G → ℝ} {d : ℕ} {M : G → Matrix (Fin d) (Fin d) ℂ}
  (h : Critical k X S v) (large : 10^132 ≤ k) (kp : 10^10 ≤ K) (fit : 12*K ≤ k)
include h kp fit

omit [IsSimpleGroup G] in
theorem second_growth (size : (log X)^12 ≤ 3*log (S.card:ℝ)) :
    K*(1+4*log X)*log X ≤ log (S.card:ℝ) := by
  have L := h.regime.log_pos
  have v₁ : K ≤ log X := by linarith only [h.big,kp,fit]
  have v₂ : 1+4*log X ≤ 5*log X := by linarith only [h.log_large]
  have v₃ := mul_le_mul_of_nonneg_right
    (mul_le_mul v₁ v₂ (by positivity) L.le) L.le
  have ge : 15*(log X)^3 ≤ (log X)^12 := by
    have le := mul_le_mul_of_nonneg_right (h.regime.log_high) (pow_nonneg L.le 3)
    linarith only [le,pow_le_pow_right₀
      (by linarith only [h.log_large] : 1 ≤ log X) (by norm_num : 4 ≤ 12),pow_pos L 3]
  linarith only [size,ge,v₃]

include large

theorem eliminate (ob : LocalObstruction.{u,0} c K)
    (m : ModelAt v k X (radiusScale k X^40) M)
    (gap : minCoeff M (dispBall v (radiusScale k X^32)) ≤ 1-c)
    (size : (log X)^12 ≤ 3*log (S.card:ℝ))
    (second : SparseCentralizers (dispBall v (radiusScale k X^8))
      (log (S.card:ℝ)/(K*(1+4*log X)))) : False := by
  let : Nonempty (Fin d) := m.model.dimension
  have reg := h.regime
  have step {n : ℕ} (np : n ≠ 0) : (log X)^6 ≤ radiusScale k X^n :=
    reg.six_fit.trans (le_self_pow₀ h.radius_exceeds.le np)
  have lp : K ≤ log X := by linarith only [h.big,kp,fit]
  have wp : K ≤ 1+4*log X := by linarith only [lp,kp]
  have ws : 1+4*log X ≤ 5*log X := by linarith only [h.log_large]
  have ge := h.coefficient_floor m.model (disp_mono (reg.log_six.trans (step (by decide))))
    (m.small.trans (pow_le_pow_right₀ h.xpos (by decide : 2 ≤ 3)))
    (h.initial_power large (by decide)) (reg.precision (by decide))
  have lo : minCoeff M (dispBall v 2) < exp (1-(1+4*log X)) := by
    have u := h.second_growth kp fit size
    have b := h.original_volume
    have r := second.mono (disp_mono (step (by decide : (8:ℕ) ≠ 0))) le_rfl
    rw [h.first] at u b r
    have g := (minCoeff_mono (disp_mono (reg.log_six.trans (step
      (by decide : (32:ℕ) ≠ 0))))).trans gap
    simpa only [mul_one] using m.improve reg ob lp wp ws zero_le_one
      (by rw [mul_one]; exact step (by decide)) u (by rw [mul_one]; exact b)
      (by rw [mul_one]; exact r) (by rw [mul_one]; exact g)
  rw [show 1-(1+4*log X) = -((4:ℕ)*log X) by norm_num,exp_neg,exp_nat_mul,
    exp_log reg.positive,← one_div] at lo
  exact (not_lt_of_ge ge.le) lo

end BabaiDiameter.Critical
