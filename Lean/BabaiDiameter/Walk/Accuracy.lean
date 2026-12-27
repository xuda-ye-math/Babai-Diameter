import BabaiDiameter.Walk.Step

/-! Uniform estimates for the step weights and the lower comparison error. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real
variable {k X : ℝ} {m : ℕ}

namespace Regime
variable (reg : Regime k X)
include reg

theorem error_pos : 0 < selectionError k := div_pos (by norm_num) reg.sqrt_k.1

theorem inverse_le_error : 1/X ≤ selectionError k := by
  have low := reg.sqrt_k.2.trans (reg.big.le.trans (log_le_self reg.positive.le))
  exact (one_div_le_one_div_of_le reg.sqrt_k.1 low).trans
    (div_le_div_of_nonneg_right (by norm_num) reg.sqrt_k.1.le)

theorem minorWeight_bound (hm : m ≤ halvings k X) :
    minorWeight k X ≤ 1/X * weight m := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (reg.weight_lower hm)
    (one_div_pos.mpr reg.positive).le)
  rw [one_div,← exp_log reg.positive,← exp_neg,← exp_add]
  simp only [log_exp,minorWeight,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right reg.lower reg.log_pos.le,reg.log_pos]

theorem minorWeight_error (hm : m ≤ halvings k X) :
    minorWeight k X ≤ selectionError k * weight m :=
  (reg.minorWeight_bound hm).trans
    (mul_le_mul_of_nonneg_right reg.inverse_le_error (weight_pos _).le)

theorem stepWeight_upper (hm : m ≤ halvings k X) : stepWeight k X m ≤ 21/10 := by
  have least : 1/X ≤ 1/40 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [reg.large])
  have le := (reg.minorWeight_bound hm).trans
    (mul_le_of_le_one_right (one_div_pos.mpr reg.positive).le (weight_le m))
  unfold stepWeight normalizer
  linarith only [least,le,weight_le m]

theorem excluded_mass : exp (-(X^12)) ≤ selectionError k := by
  apply le_trans _ reg.inverse_le_error
  rw [exp_neg,one_div,inv_le_inv₀ (exp_pos _) reg.positive]
  exact (le_self_pow₀ reg.xpos (by decide : 12 ≠ 0)).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))

theorem exp_error (small : selectionError k ≤ 1/2) :
    exp (selectionError k) ≤ 1 + 2 * selectionError k := by
  have le : selectionError k < 1 := by linarith
  apply (exp_bound_div_one_sub_of_interval reg.error_pos.le le).trans
  rw [div_le_iff₀ (by linarith)]
  linarith only [mul_le_mul_of_nonneg_left small reg.error_pos.le]

end Regime
end BabaiDiameter
