import BabaiDiameter.LogLog.BridgeStripRank

/-! Separate the commutator budget between the exceptional columns and the spectral gap. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Strip
open ContinuousLinearMap

variable (N : Scale)

theorem small_count {n : ℝ} (nn : 0 ≤ n) (count : N.power 518 * n ≤ N.R*N.J) :
    4*n ≤ N.J/(2*N.power 500) := by
  have k : 8 * N.power 500 * N.R ≤ N.power 518 := by
    rw [mul_assoc,N.power_R]
    apply (mul_le_mul_of_nonneg_right
      (by linarith only [N.R_large] : 8 ≤ N.R) (N.power_pos _).le).trans
    rw [mul_comm, N.power_R]
    exact N.power_mono (by decide)
  rw [le_div_iff₀ (mul_pos (by norm_num) (N.power_pos _))]
  apply le_of_mul_le_mul_left _ N.Rp
  linarith only [(mul_le_mul_of_nonneg_right k nn).trans count]

theorem far_factor :
    8 * N.R^2 * N.power 1740 * N.power 500 ≤ N.power 2280 := by
  rw [← N.power_eq 2, mul_assoc, mul_assoc, N.power_mul,N.power_mul]
  apply (mul_le_mul_of_nonneg_right
    (by linarith only [N.R_large] : 8 ≤ N.R) (N.power_pos _).le).trans
  rw [mul_comm,N.power_R]
  exact N.power_mono (by decide)

theorem far_cost {c e : ℝ} (cp : 0 ≤ c) (cs : c ≤ N.R)
    (hs : e ≤ N.J/N.power 2280) :
    4*c^2*e/(gap N)^2 ≤ N.J/(2*N.power 500) := by
  have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*c^2 by positivity)
  have b := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ cp cs 2) (by norm_num : (0:ℝ) ≤ 4))
    (div_nonneg N.Jp.le (N.power_pos 2280).le)
  apply (div_le_div_of_nonneg_right (h.trans b) (sq_nonneg _)).trans
  rw [gap, div_pow, one_pow, N.power_sq, one_div, div_inv_eq_mul, ← mul_div_assoc, div_mul_eq_mul_div,
    div_le_div_iff₀ (N.power_pos _) (mul_pos (by norm_num) (N.power_pos _))]
  linarith only [mul_le_mul_of_nonneg_right (far_factor N) N.Jp.le]

theorem residual_cost {θ : ℝ} (hi : θ ≤ 2*base N) :
    √θ * N.R^(0.001:ℝ) * (N.R^(0.01:ℝ)*N.J) ≤ N.J / N.power 174 := by
  have v := rpow_nonneg N.Rp.le (0.001:ℝ)
  have w := mul_nonneg (rpow_nonneg N.Rp.le (0.01:ℝ)) N.Jp.le
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (residual_root N hi) v) w).trans
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_div_iff₀ (N.power_pos _) (N.power_pos _)]
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (loss N) N.Jp.le) (N.power_pos 174).le
  rw [mul_right_comm N.R, mul_comm N.R, N.power_R] at h
  linarith only [h]

end Strip

end BabaiDiameter.LogLog.Bridge
