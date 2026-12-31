import BabaiDiameter.LogLog.CycleScalarSpectrum

/-! Uniform bounds for the spectrum and its logarithm. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum.CycleScalar
open Real Finset

variable {m : ℕ} {u : ℝ} {z : ℂ}

theorem edge (hm : 4 ≤ m) (up : 0 < u) (us : u < 1)
    (gap : 1/(8*(m:ℝ)^3) ≤ 1 - weight m u 1) :
    1/(8*(m:ℝ)^3) ≤ 1 - (weight m u 1)^2 := by
  obtain ⟨a,b⟩ := bound up.le us.le (by omega : 1 < m)
  rw [sq]
  exact gap.trans (sub_le_sub_left (mul_le_of_le_one_right a b) 1)

theorem range_value (hm : 4 ≤ m) (up : 0 < u) (us : u < 1)
    (gap : 1/(8*(m:ℝ)^3) ≤ 1 - weight m u 1) (hz : z^m = 1) :
    1/(100*(m:ℝ)^3) ≤ value m u z ∧ value m u z ≤ 100*(m:ℝ) := by
  have mp : 0 < m := by omega
  have nz := Complex.norm_eq_one_of_pow_eq_one hz mp.ne'
  have nu : ‖z*(u:ℂ)‖ = u := by rw [norm_mul,nz,one_mul,Complex.norm_of_nonneg up.le]
  have pos : 0 < ‖1-z*(u:ℂ)‖ := by
    have e := norm_sub_norm_le 1 (z*(u:ℂ))
    rw [norm_one,nu] at e
    exact (sub_pos.mpr us).trans_le e
  have den : ‖1-z*(u:ℂ)‖ ≤ 2 := by
    have e := norm_sub_le 1 (z*(u:ℂ))
    rw [norm_one,nu] at e
    linarith only [e,us]
  have hn := (edge hm up us gap).trans (compare hm up.le)
  constructor
  · refine le_trans ?_ (div_le_div₀ ((show 0 ≤ 1/(8*(m:ℝ)^3) by positivity).trans hn)
      hn (pow_pos pos 2) (pow_le_pow_left₀ pos.le den 2))
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [show 0 ≤ (m:ℝ)^3 by positivity])
  · have e := norm_sum_le (range m) (fun i => (weight m u i : ℂ)*z^i)
    rw [spectrum up us mp hz,Complex.norm_real,Real.norm_eq_abs] at e
    refine ((le_abs_self _).trans e).trans ?_
    calc
      _ ≤ ∑ _i ∈ range m, (1:ℝ) := by
        apply sum_le_sum
        intro i hi
        obtain ⟨a,b⟩ := bound up.le us.le (mem_range.mp hi)
        rw [norm_mul,norm_pow,nz,one_pow,mul_one,Complex.norm_of_nonneg a]
        exact b
      _ ≤ _ := by simp; linarith [Nat.cast_nonneg (α := ℝ) m]

theorem log_bound (hm : 4 ≤ m) {x : ℝ}
    (hx : 1/(100*(m:ℝ)^3) ≤ x ∧ x ≤ 100*(m:ℝ)) : |log x| ≤ 20*log m := by
  have m4 : (4:ℝ) ≤ m := by exact_mod_cast hm
  have mp : (0:ℝ) < m := by linarith
  have m1 : (1:ℝ) ≤ m := by linarith
  have upper : 100*(m:ℝ)^3 ≤ (m:ℝ)^20 := by
    calc
      _ ≤ (m:ℝ)^4 * (m:ℝ)^3 := mul_le_mul_of_nonneg_right
        ((show (100:ℝ) ≤ 4^4 by norm_num).trans
          (pow_le_pow_left₀ (by norm_num) m4 _)) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ m1 (by decide)
  have xp : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  rw [abs_le,show (20:ℝ)*log m = log ((m:ℝ)^20) by rw [log_pow]; norm_num]
  constructor
  · rw [← log_inv,← one_div]
    exact log_le_log (by positivity) ((one_div_le_one_div_of_le (by positivity) upper).trans hx.1)
  · refine log_le_log xp (hx.2.trans (le_trans ?_ upper))
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ m1 (by decide)) (by norm_num)

end BabaiDiameter.LogLog.Quantum.CycleScalar
