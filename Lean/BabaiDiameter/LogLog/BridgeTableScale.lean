import BabaiDiameter.LogLog.BridgeTableWords

/-! Numerical room for testing an additional list of conjugators in one pair. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Road

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

def trial (N : Scale) (i : ℕ) := (1+2*N.growth)*radius N i

theorem radius_next (N : Scale) (i : ℕ) : radius N (i+1) = radius N i/N.R := by
  rw [radius,radius,Nat.cast_succ,←sub_sub,rpow_sub N.Rp,rpow_one]

theorem tol_next (N : Scale) (f : ℝ) (i : ℕ) : tol N f (i+1) = 10*tol N f i := by
  rw [tol,tol,pow_succ]
  ring

theorem trial_pos (N : Scale) (i : ℕ) : 0 < trial N i :=
  mul_pos (by linarith only [N.growth_pos]) (radius_pos _ _)

theorem trial_le (N : Scale) (i : ℕ) : trial N i ≤ N.R^(0.335:ℝ) := by
  have h : 1 + 2*N.growth ≤ 3*N.growth := by linarith only [N.growth_one]
  have c : 3 ≤ N.R^(0.0005:ℝ) := by
    rw [rpow_def_of_pos N.Rp]
    exact le_trans (by linarith only [N.log_large]) (add_one_le_exp _)
  have b := h.trans (mul_le_mul_of_nonneg_right c N.growth_pos.le)
  apply (mul_le_mul b (radius_root N i) (radius_pos _ _).le
    (mul_nonneg (rpow_nonneg N.Rp.le _) N.growth_pos.le)).trans
  rw [Scale.growth,←rpow_add N.Rp,←rpow_add N.Rp]
  exact rpow_le_rpow_of_exponent_le N.R1 (by norm_num)

theorem trial_next (N : Scale) (i : ℕ) : trial N i/N.R^3 ≤ radius N (i+1) := by
  rw [radius_next,trial,div_le_div_iff₀ (pow_pos N.Rp _) N.Rp]
  have b : 1+2*N.growth ≤ N.R^2 := by
    have e := mul_le_mul_of_nonneg_right (by linarith only [N.R_large] : 3 ≤ N.R) N.Rp.le
    rw [sq]
    linarith only [e,N.growth_le,N.R1]
  rw [mul_right_comm,mul_comm (radius N i),show N.R^3 = N.R^2*N.R from pow_succ _ 2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b N.Rp.le) (radius_pos _ _).le

theorem growth_space (N : Scale) (i : ℕ) :
    N.growth^2+N.growth*radius N i ≤ N.R := by
  have y : N.growth^2 ≤ √N.R := by
    rw [Scale.growth,sq,←rpow_add N.Rp,Real.sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le N.R1 (by norm_num)
  have a : N.growth*radius N i ≤ √N.R := by
    apply (mul_le_mul_of_nonneg_left (radius_root N i) N.growth_pos.le).trans
    rw [Scale.growth,←rpow_add N.Rp,Real.sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le N.R1 (by norm_num)
  have b := mul_le_mul_of_nonneg_right N.sqrt_large (sqrt_nonneg N.R)
  rw [←sq,sq_sqrt N.Rp.le] at b
  linarith only [y,a,b,sqrt_nonneg N.R]

end BabaiDiameter.LogLog.Bridge.Road
