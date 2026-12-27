import BabaiDiameter.Dimension.Models
import BabaiDiameter.Reduction.Moments

/-! Turning dimension bounds into lower bounds for the logarithmic initial volume. -/
set_option autoImplicit false
namespace BabaiDiameter.Critical
open Real
variable {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G] {S : Finset G}
  {k X : ℝ} {v : G → ℝ} (h : Critical k X S v) (large : 10^132 ≤ k)
include h large

theorem initial_volume : k * log X * (1 + log (log X)) ≤ log (S.card:ℝ) := by
  have up := h.scale_pos
  have ap := h.regime.allowance_one
  have pos := zero_lt_one.trans_le ap
  have t : 10^13 * (1 + log (log X)) * allowance X^2 ≤ k * log X := by
    have b : 1 + log (log X) ≤ 101*allowance X := by
      linarith only [ap,Regime.log_log_bound (X:=X)]
    have le := mul_le_mul_of_nonneg_right b (sq_nonneg (allowance X))
    linarith only [le,mul_le_mul_of_nonneg_right large h.regime.log_pos.le,
      h.regime.allowance_bound (n:=3) (by decide),h.regime.log_pos]
  apply le_of_mul_le_mul_right _ (show 0 < 10^13*allowance X^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left t up.le,h.letters_lower large]

theorem initial_scale : k*log X ≤ log (S.card:ℝ) := by
  have lp : 0 ≤ log (log X) := log_nonneg (by linarith [h.log_large])
  exact (le_mul_of_one_le_right h.scale_pos.le (by linarith : 1 ≤ 1+log (log X))).trans
    (h.initial_volume large)

theorem initial_card : radiusScale k X ≤ S.card :=
  (le_log_iff_exp_le (Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨1,h.optimal.1.unit⟩))).mp (h.initial_scale large)

theorem initial_power {n : ℕ} (hn : n ≤ 10^20) : X^n ≤ (S.card:ℝ) :=
  (h.regime.dominates_fixed hn).trans (h.initial_card large)

theorem initial_log_power {n : ℕ} (hn : n ≤ 10^20) : (log X)^n ≤ (S.card:ℝ) :=
  (pow_le_pow_left₀ h.regime.log_pos.le (log_le_self h.regime.positive.le) _).trans
    (h.initial_power large hn)

end BabaiDiameter.Critical
