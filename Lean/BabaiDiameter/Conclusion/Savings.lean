import BabaiDiameter.Conclusion.Second

/-! Absorption of the explicit centralizer losses in both obstruction budgets. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real

structure Savings (k X K F : ℝ) : Prop where
  reg : Regime k X
  kp : 10^10 ≤ K
  fp : 1 ≤ F
  big : 10^16*F*K ≤ k

namespace Savings
variable {k X K F H W d : ℝ} (a : Savings k X K F)
include a

theorem Kpos : 0 < K := lt_of_lt_of_le (by norm_num) a.kp
theorem Fpos : 0 < F := zero_lt_one.trans_le a.fp
theorem kpos : 0 < k := lt_of_lt_of_le (by norm_num) a.reg.lower
theorem fit : 12*K ≤ k := by
  linarith only [a.big,mul_le_mul_of_nonneg_right a.fp a.Kpos.le,a.kp]

theorem common (hn : 0 ≤ H) (ws : W ≤ 5*log X) :
    10*F*(H/(log X)^6)*(K*W) ≤ H := by
  have lp := a.reg.log_pos
  have z := mul_le_mul_of_nonneg_left ws (mul_nonneg a.Fpos.le a.Kpos.le)
  have le := mul_le_mul_of_nonneg_right (a.big.trans a.reg.big.le) lp.le
  have enough : 10*F*K*W ≤ (log X)^6 := by
    linarith only [z,le,pow_le_pow_right₀ (by linarith only [a.reg.log_high] : 1 ≤ log X)
      (by decide : 2 ≤ 6),sq_nonneg (log X)]
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right enough hn]

theorem dimension (hn : 0 ≤ H) (dn : 0 ≤ d)
    (dim : d*(k*log X) ≤ 300001*H*allowance X) :
    2*F*d*(K*(1+12*log (log X))) ≤ H := by
  have u := a.reg.parameter_positive
  have fn := a.Fpos
  have kn := a.Kpos
  have ap := a.reg.allowance_one
  have w : 1+12*log (log X) ≤ 1300*allowance X :=
    by linarith only [ap,Regime.log_log_bound (X:=X)]
  have step := mul_le_mul_of_nonneg_left w (show 0 ≤ 2*F*d*K by positivity)
  apply le_trans (b := 2*F*d*K*(1300*allowance X)) (by linarith only [step])
  apply le_of_mul_le_mul_right _ u
  have dim' := mul_le_mul_of_nonneg_right dim
    (show 0 ≤ 2600*F*K*allowance X by have : 0 < allowance X := exp_pos _; positivity)
  have budget := mul_le_mul_of_nonneg_right a.big
    (mul_nonneg hn a.reg.log_pos.le)
  have cap := mul_le_mul_of_nonneg_right (a.reg.allowance_bound (by decide : 2 ≤ 100))
    (show 0 ≤ H*F*K by positivity)
  linarith only [dim',cap,budget,show 0 ≤ H*F*K*log X by have := a.reg.log_pos; positivity]

end Savings
end BabaiDiameter
