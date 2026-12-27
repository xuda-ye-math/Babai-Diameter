import BabaiDiameter.Dimension.Geodesic

/-! A fixed hundredth power of the logarithm controls all enlarged short balls. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real
variable {k X : ℝ}

noncomputable def allowance (X : ℝ) := exp (log (log X)/100)

namespace Regime
variable (h : Regime k X)
include h

theorem allowance_one : 1 ≤ allowance X :=
  Real.one_le_exp_iff.mpr (div_nonneg (log_nonneg (by linarith [h.log_high])) (by norm_num))

theorem allowance_power : allowance X ^ 100 = log X := by
  rw [allowance,← exp_nat_mul,show ((100:ℕ):ℝ)*(log (log X)/100)=log (log X) by
    norm_num; ring,exp_log h.log_pos]

theorem allowance_bound {n : ℕ} (hn : n ≤ 100) : allowance X^n ≤ log X :=
  (pow_le_pow_right₀ h.allowance_one hn).trans_eq h.allowance_power

theorem growth_factor {n : ℕ} (hn : n ≤ 1000) :
    (radiusScale k X^n) ^ (log (log X)/(10^5*(k*log X))) ≤ allowance X := by
  have up := h.parameter_positive
  have qp : 0 < radiusScale k X := exp_pos _
  rw [rpow_def_of_pos (by positivity),log_pow,radiusScale,log_exp,allowance,exp_le_exp]
  have hp : 0 ≤ log (log X) := log_nonneg (by linarith [h.log_high])
  have le : (n:ℝ) ≤ 1000 := by exact_mod_cast hn
  have eq : (n:ℝ)*(k*log X)*(log (log X)/(10^5*(k*log X))) =
      (n:ℝ)*log (log X)/10^5 := by field_simp; rw [div_eq_iff up.ne']; ring
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_right le hp]

omit h in
theorem log_log_bound : log (log X) ≤ 100 * allowance X := by
  unfold allowance
  linarith only [add_one_le_exp (log (log X)/100)]

theorem allowance_le_u : allowance X ≤ k*log X := by
  have le := h.allowance_bound (n:=1) (by decide)
  rw [pow_one] at le
  exact le.trans (le_mul_of_one_le_left h.log_pos.le (by linarith [h.lower]))

end Regime

namespace Critical
variable {G : Type*} [Group G] [Fintype G] [Nontrivial G] {S : Finset G} {v : G → ℝ}
  (h : Critical k X S v)
include h

theorem ball_growth {n : ℕ} (small : n ≤ 1000) :
    log ((dispBall v (radiusScale k X^n)).card:ℝ) ≤ log (S.card:ℝ)*allowance X :=
  (h.growth _ (one_le_pow₀ h.radius_exceeds.le)).trans
    (mul_le_mul_of_nonneg_left (h.regime.growth_factor small) h.optimal.1.positive.le)

theorem letters_volume : k*log X ≤ log (S.card:ℝ)*allowance X := by
  have le := h.ball_growth (n:=1) (by decide)
  rw [pow_one] at le
  exact h.short_volume.trans le

theorem short_window_volume :
    windowVolume v (radiusScale k X) (radiusScale k X^40) ≤ log (S.card:ℝ)*allowance X := by
  rw [windowVolume,← pow_add]
  exact h.ball_growth (by decide)

theorem short_dimension {d : ℕ}
    (bound : (d:ℝ) ≤ 100001 +
      200000 * windowVolume v (radiusScale k X) (radiusScale k X^40) / (k * log X)) :
    (d:ℝ)*(k*log X) ≤ 300001*log (S.card:ℝ)*allowance X := by
  have up := h.scale_pos
  have a := mul_le_mul_of_nonneg_right bound up.le
  rw [add_mul,div_mul_cancel₀ _ up.ne'] at a
  linarith only [a,h.letters_volume,h.short_window_volume]

end Critical
end BabaiDiameter
