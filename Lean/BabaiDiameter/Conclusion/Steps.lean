import BabaiDiameter.Conclusion.Rescale

/-! A finite sequence of disjoint radius intervals starting at Q to the tenth. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real Finset
variable {k X : ℝ}

noncomputable def intervals (X : ℝ) := ⌈10^6*allowance X⌉₊

namespace Regime
variable (h : Regime k X)
include h

omit h in
theorem interval_lower (X : ℝ) : 10^6*allowance X ≤ intervals X := Nat.le_ceil _

omit h in
theorem interval_pos (X : ℝ) : 0 < intervals X :=
  Nat.ceil_pos.mpr (by unfold allowance; positivity)

theorem interval_upper : (intervals X:ℝ) ≤ (10^6+1)*allowance X := by
  have p : 0 < allowance X := exp_pos _
  unfold intervals
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ 10^6*allowance X by positivity),h.allowance_one]

theorem loglog_nonneg : 0 ≤ log (log X) := log_nonneg (by linarith only [h.log_high])

theorem intervals_fit : ((log X)^6)^intervals X ≤ radiusScale k X := by
  have lp := h.log_pos
  rw [radiusScale,← log_le_iff_le_exp (by positivity),log_pow,log_pow,Nat.cast_ofNat]
  have step := mul_le_mul h.interval_upper (log_log_bound (X:=X))
    h.loglog_nonneg (Nat.cast_nonneg _ |>.trans h.interval_upper)
  linarith only [step,h.allowance_bound (n:=2) (by norm_num),h.parameter_bounds.1,h.log_pos]

theorem log_six : 2 ≤ (log X)^6 :=
  le_trans (by linarith only [h.log_high] : 2 ≤ log X)
    (le_self_pow₀ (by linarith only [h.log_high]) (by norm_num))

theorem six_fit : (log X)^6 ≤ radiusScale k X :=
  (le_self_pow₀ (by linarith only [h.log_six]) (interval_pos X).ne').trans h.intervals_fit

theorem fits {i : ℕ} (hi : i ≤ intervals X) :
    ((log X)^6)^i*radiusScale k X^10 ≤ radiusScale k X^11 := by
  rw [show 11 = 10+1 by norm_num,pow_succ (radiusScale k X) 10,mul_comm (radiusScale k X^10)]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀
    (by linarith only [h.log_six] : 1 ≤ (log X)^6) hi).trans h.intervals_fit)
      (pow_nonneg (exp_pos _).le _)

theorem from_ten (i : ℕ) :
    radiusScale k X^10 ≤ ((log X)^6)^i*radiusScale k X^10 :=
  le_mul_of_one_le_left (pow_nonneg (exp_pos _).le _)
    (one_le_pow₀ (by linarith only [h.log_six]))

end Regime
end BabaiDiameter
