import BabaiDiameter.LogLog.CycleScalarGain

/-! Finite Fourier interpolation of the scalar logarithm on all roots of unity. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum.CycleScalar
open Real Finset

variable {m : ℕ} {u : ℝ} {ω z : ℂ}

def fourier (m : ℕ) (u : ℝ) (ω : ℂ) (i : ℕ) :=
  (m:ℂ)⁻¹ * ∑ j ∈ range m, (log (value m u (ω^j)) : ℂ) * ((ω^j)⁻¹)^i

theorem constant (m : ℕ) (u : ℝ) (ω : ℂ) : fourier m u ω 0 = -(cost m u ω : ℂ) := by
  rw [fourier,cost]
  rw [neg_div,Complex.ofReal_neg,neg_neg,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_sum,div_eq_mul_inv,mul_comm]
  simp only [pow_zero,mul_one]

theorem root_power (root : IsPrimitiveRoot ω m) (i : ℕ) : (ω^i)^m = 1 := by
  rw [← pow_mul,mul_comm,pow_mul,root.pow_eq_one,one_pow]

private theorem orthogonal (hm : 0 < m) (root : IsPrimitiveRoot ω m) {i j : ℕ}
    (hi : i < m) (hj : j < m) :
    ∑ l ∈ range m, ((ω^i)⁻¹*ω^j)^l = if i = j then (m:ℂ) else 0 := by
  have nz : ω^i ≠ 0 := pow_ne_zero _ (root.ne_zero hm.ne')
  by_cases h : i = j
  · subst j
    simp [inv_mul_cancel₀ nz]
  · have ne : (ω^i)⁻¹*ω^j ≠ 1 := by
      rw [mul_comm,Ne, mul_inv_eq_one₀ nz]
      exact fun e => h (root.pow_inj hi hj e.symm)
    rw [ite_eq_right h,geom_sum_eq ne,mul_pow,inv_pow,root_power root,root_power root]
    simp

theorem interpolate (hm : 0 < m) (root : IsPrimitiveRoot ω m) (u : ℝ) (hz : z^m = 1) :
    ∑ i ∈ range m, fourier m u ω i * z^i = (log (value m u z) : ℂ) := by
  have _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨j,hj,rfl⟩ := root.eq_pow_of_pow_eq_one hz
  let a (k : ℕ) := (log (value m u (ω^k)) : ℂ)
  have step (i : ℕ) : fourier m u ω i * (ω^j)^i =
      (m:ℂ)⁻¹ * ∑ k ∈ range m, a k * ((ω^k)⁻¹ * ω^j)^i := by
    rw [fourier,mul_assoc,sum_mul]
    simp only [a,mul_pow,mul_assoc]
  rw [sum_congr rfl (fun i _ => step i),← mul_sum,sum_comm]
  simp only [← mul_sum]
  have eq (k : ℕ) (hk : k ∈ range m) :
      a k * (∑ l ∈ range m, ((ω^k)⁻¹*ω^j)^l) = if k = j then a k * m else 0 := by
    rw [orthogonal hm root (mem_range.mp hk) hj,mul_ite,mul_zero]
  rw [sum_congr rfl eq,sum_ite_eq',ite_eq_left (mem_range.mpr hj),mul_comm (a j),
    inv_mul_cancel_left₀ (by exact_mod_cast hm.ne' : (m:ℂ) ≠ 0)]

theorem small (hm : 4 ≤ m) (root : IsPrimitiveRoot ω m) (up : 0 < u) (us : u < 1)
    (gap : 1/(8*(m:ℝ)^3) ≤ 1 - weight m u 1) (i : ℕ) :
    ‖fourier m u ω i‖ ≤ 20 * log m := by
  have mp : 0 < m := by omega
  have mr : 0 < (m:ℝ) := by exact_mod_cast mp
  rw [fourier,norm_mul,norm_inv,Complex.norm_natCast]
  apply (inv_mul_le_iff₀ mr).mpr
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range m, 20 * log m := by
      apply sum_le_sum
      intro j _
      rw [norm_mul,norm_pow,norm_inv,Complex.norm_eq_one_of_pow_eq_one (root_power root j)
        mp.ne',inv_one,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact log_bound hm (range_value hm up us gap (root_power root j))
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

end BabaiDiameter.LogLog.Quantum.CycleScalar
