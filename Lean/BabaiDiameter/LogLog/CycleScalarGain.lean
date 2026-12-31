import BabaiDiameter.LogLog.CycleScalarBounds
import Mathlib.FieldTheory.KummerExtension

/-! Multiplication over all roots yields the per-cycle logarithmic gain. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum.CycleScalar
open Real Finset

variable {m : ℕ} {u : ℝ} {ω : ℂ}

theorem product (hm : 0 < m) (root : IsPrimitiveRoot ω m) (us : u^m < 1) :
    ∏ j ∈ range m, ‖1-ω^j*u‖ = 1-u^m := by
  have h := X_pow_sub_C_eq_prod root hm (rfl : (u:ℂ)^m = (u:ℂ)^m)
  apply_fun Polynomial.eval 1 at h
  simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
    one_pow,Polynomial.eval_prod] at h
  rw [← norm_prod,← h,← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_of_nonneg (sub_pos.mpr us).le]

def cost (m : ℕ) (u : ℝ) (ω : ℂ) :=
  - (∑ j ∈ range m, log (value m u (ω^j))) / (m:ℝ)

theorem cost_formula (hm : 0 < m) (root : IsPrimitiveRoot ω m) (up : 0 < u)
    (us : u < 1) (pos : 0 < numerator m u) :
    cost m u ω = -log (numerator m u) + (2*log (1-u^m))/(m:ℝ) := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have less : u^m < 1 := pow_lt_one₀ up.le us hm.ne'
  have nz (j : ℕ) (_ : j ∈ range m) : ‖1-ω^j*u‖ ≠ 0 := by
    have e := norm_sub_norm_le 1 (ω^j * (u:ℂ))
    rw [norm_one,norm_mul,norm_pow,Complex.norm_eq_one_of_pow_eq_one root.pow_eq_one hm.ne',
      one_pow,one_mul,Complex.norm_of_nonneg up.le] at e
    exact ((sub_pos.mpr us).trans_le e).ne'
  have term (j : ℕ) (hj : j ∈ range m) : log (value m u (ω^j)) =
      log (numerator m u) - 2*log ‖1-ω^j*u‖ := by
    rw [value,log_div pos.ne' (pow_ne_zero 2 (nz j hj)),log_pow]
    norm_num
  rw [cost,sum_congr rfl term,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    ← mul_sum,← log_prod nz,product hm root less]
  field_simp
  ring

theorem gain (hm : 4 ≤ m) (root : IsPrimitiveRoot ω m) (up : 0 < u)
    (us : u < 1) (tail : 1-u^m ≤ 1/m) (gap : 1/(8*(m:ℝ)^3) ≤ 1 - weight m u 1) :
    2*log m / (m:ℝ) ≤ -log (1-(weight m u 1)^2) - cost m u ω := by
  have mp : 0 < m := by omega
  have mr : 0 < (m:ℝ) := by exact_mod_cast mp
  have b := compare hm up.le
  have a : 0 < 1-(weight m u 1)^2 := lt_of_lt_of_le (by positivity) (edge hm up us gap)
  rw [cost_formula mp root up us (a.trans_le b)]
  have l := log_le_log (sub_pos.mpr (pow_lt_one₀ up.le us mp.ne')) tail
  rw [one_div,log_inv] at l
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left l
    (by norm_num : (0:ℝ) ≤ 2)) mr.le
  rw [mul_neg,neg_div] at h
  linarith only [h,log_le_log a b]

end BabaiDiameter.LogLog.Quantum.CycleScalar
