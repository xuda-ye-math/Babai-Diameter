import BabaiDiameter.LogLog.BridgeDifferential

/-! The exponential tail absorbs the geometric and inverse factors
in the two-body comparison. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Scale
variable (s : Scale) {σ ε t : ℝ}

def beta := 4*s.L*exp (-s.J*s.R/4)

theorem beta_pos : 0 < s.beta := mul_pos (mul_pos (by norm_num) s.Lp) (exp_pos _)

theorem beta_sq : s.beta^2 = (4*s.L)^2 * exp (-s.J*s.R/2) := by
  rw [beta,mul_pow,sq (exp _),← exp_add,show -s.J*s.R/4 + -s.J*s.R/4 = -s.J*s.R/2 by ring]

theorem length_upper : 4*s.L ≤ s.power 1155 := by
  have b : 4*√s.R ≤ s.R := by
    linarith only [mul_le_mul_of_nonneg_right s.sqrt_large (sqrt_nonneg s.R),
      sqrt_nonneg s.R,sq_sqrt s.Rp.le]
  rw [L,mul_left_comm]
  apply (mul_le_mul_of_nonneg_left b s.Tp.le).trans
  rw [T,s.power_R]
  exact s.power_mono (by decide)

theorem exponential_margin : s.power 1158 * (1+s.J) ≤ exp (s.J*s.R/8) := by
  have m : 1158*log s.R + s.J ≤ s.J*s.R/8 := by
    have a := mul_le_mul_of_nonneg_right s.J_half s.Rp.le
    have b := mul_le_mul_of_nonneg_left s.R_large s.Jp.le
    linarith only [a,b,s.log_scale,s.log_pos,s.Jp]
  have e : s.power 1158 = exp (1158*log s.R) := by
    rw [show (1158:ℝ) = ↑(1158:ℕ) by norm_num,exp_nat_mul,exp_log s.Rp]
    exact s.power_eq _
  apply (mul_le_mul_of_nonneg_left (show 1+s.J ≤ exp s.J by
    rw [add_comm]; exact add_one_le_exp _) (s.power_pos 1158).le).trans
  rw [e,← exp_add]
  exact exp_le_exp.mpr m

namespace Window
variable {s : Scale} (w : s.Window σ ε t)
include w

theorem inv_time : (√t)⁻¹ ≤ 2*(1+s.J) := by
  have a : 1 ≤ σ*√s.J := by
    apply le_trans _ w.1
    have m := s.power_mono (show 1 ≤ 1150 by decide)
    rw [s.power_one] at m
    exact s.R1.trans m
  have b := pow_le_pow_left₀ (by norm_num) a 2
  rw [mul_pow,sq_sqrt s.Jp.le] at b
  have u : (√t)⁻¹ ≤ 2*√s.J := by
    rw [inv_le_iff_one_le_mul₀ (sqrt_pos.mpr w.tp)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt w.tp.le,sq_sqrt s.Jp.le]
    linarith only [b,mul_le_mul_of_nonneg_right w.2.2.2.2.1 s.Jp.le]
  exact u.trans (by linarith only [sq_nonneg (√s.J-1),sq_sqrt s.Jp.le,s.Jp])

theorem correction : 1 + 8/(ε^2*√t) ≤ s.power 3 * (1+s.J) := by
  have h := pow_le_pow_left₀ (inv_nonneg.mpr w.ep.le) (w.inv.trans s.A_le) 2
  have j := s.Jp
  have b := mul_le_mul h w.inv_time (inv_nonneg.mpr (sqrt_nonneg _)) (sq_nonneg _)
  have c : 1 ≤ s.R^2 * (1+s.J) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ s.R1) (by linarith only [s.Jp])
  have a := mul_le_mul_of_nonneg_right s.R_large
    (show 0 ≤ s.R^2*(1+s.J) by positivity)
  rw [s.power_eq,div_eq_mul_inv,mul_inv,← inv_pow]
  linarith only [a,b,c]

theorem total_error : s.beta * (1+8/(ε^2*√t)) ≤ exp (-s.J*s.R/8) := by
  have r := mul_le_mul s.length_upper w.correction
    (by positivity) (s.power_pos _).le
  rw [← mul_assoc,s.power_mul] at r
  rw [beta,mul_right_comm]
  apply (mul_le_mul_of_nonneg_right (r.trans s.exponential_margin) (exp_nonneg _)).trans_eq
  rw [← exp_add]
  congr 1
  ring

end Window
end Scale

end BabaiDiameter.LogLog.Bridge
