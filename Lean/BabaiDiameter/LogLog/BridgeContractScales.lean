import BabaiDiameter.LogLog.BridgeContractReady

/-! Numerical room for changes of scale and for fixed constants in a pair of segments. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Scale
variable (N : Scale)

def growth := N.R^(0.001:ℝ)
theorem growth_pos : 0 < N.growth := rpow_pos_of_pos N.Rp _
theorem growth_one : 1 ≤ N.growth := one_le_rpow N.R1 (by norm_num)
theorem growth_le : N.growth ≤ N.R := Strip.lip_one N
theorem growth_sq : N.growth^2 ≤ N.R := by
  rw [growth,sq,← rpow_add N.Rp]
  exact rpow_le_self_of_one_le N.R1 (by norm_num)

theorem count_le {k : ℝ} (h : k ≤ N.R^(0.002:ℝ)) : k ≤ N.R :=
  h.trans (rpow_le_self_of_one_le N.R1 (by norm_num))

theorem room_mono {i j : ℕ} (h : i ≤ j) {r : ℝ} (p : 0 ≤ r) :
    r/N.R^j ≤ r/N.R^i :=
  div_le_div_of_nonneg_left p (pow_pos N.Rp _) (pow_le_pow_right₀ N.R1 h)

theorem room_gain {i j : ℕ} (h : i+1 ≤ j) {c r : ℝ} (b : c ≤ N.R) (p : 0 ≤ r) :
    c*(r/N.R^j) ≤ r/N.R^i := by
  apply (mul_le_mul_of_nonneg_right b (div_nonneg p (pow_nonneg N.Rp.le _))).trans
  rw [← N.power_eq,← N.power_eq i]
  exact N.interval_ratio i j h r p

theorem radius_le {r : ℝ} (h : r ≤ N.R^(0.335:ℝ)) : r ≤ N.R^(0.4:ℝ) :=
  h.trans (rpow_le_rpow_of_exponent_le N.R1 (by norm_num))

theorem radius_R {r : ℝ} (h : r ≤ N.R^(0.335:ℝ)) : r ≤ N.R :=
  h.trans (rpow_le_self_of_one_le N.R1 (by norm_num))

theorem radius_three {r : ℝ} (h : r ≤ N.R^(0.335:ℝ)) :
    3*N.growth*r ≤ N.R^(0.4:ℝ) := by
  have c : 3 ≤ N.R^(0.064:ℝ) := by
    rw [rpow_def_of_pos N.Rp]
    exact le_trans (by linarith only [N.log_large]) (add_one_le_exp _)
  apply (mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num : (0:ℝ) ≤ 3)
    N.growth_pos.le)).trans
  rw [growth,mul_assoc,← rpow_add N.Rp]
  exact (mul_le_mul_of_nonneg_right c (rpow_nonneg N.Rp.le _)).trans_eq
    (by rw [← rpow_add N.Rp]; norm_num)

theorem radius_double {r : ℝ} (p : 0 < r) (h : r ≤ N.R^(0.335:ℝ)) :
    2*r ≤ N.R^(0.4:ℝ) :=
  (mul_le_mul_of_nonneg_right (by linarith only [N.growth_one] : 2 ≤ 3*N.growth)
    p.le).trans (N.radius_three h)

theorem radius_square {r : ℝ} (h : r ≤ N.R^(0.4:ℝ)) : r ≤ N.R^2 :=
  (h.trans (rpow_le_self_of_one_le N.R1 (by norm_num))).trans (le_self_pow₀ N.R1 (by decide))

end Scale

end BabaiDiameter.LogLog.Bridge
