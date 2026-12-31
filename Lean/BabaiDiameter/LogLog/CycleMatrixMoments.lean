import BabaiDiameter.LogLog.CycleMatrixLeak

/-! A polynomial moment with one exceptional exponent. The covariance,
the logarithm and the two shifted moments all have this form. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace Cycle

variable {G I J : Type} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {m j : ℕ} {K n ε M : ℝ} {A : Matrix I I ℂ} {P : Matrix I J ℂ}

theorem deviation (f c : ℕ → ℂ) (jm : j < m) (atj : f j = (n:ℂ))
    (small : ∀ i < m, i ≠ j → ‖f i‖ ≤ ε) (bound : ∀ i < m, ‖c i‖ ≤ M) (ep : 0 ≤ ε) :
    |(∑ i ∈ range m, (c i*f i).re) - (c j).re*n| ≤ m*M*ε := by
  have term (i : ℕ) (hi : i ∈ range m) :
      |(c i*f i).re-(if i = j then (c j).re*n else 0)| ≤ M*ε := by
    have h := bound i (mem_range.mp hi)
    by_cases e : i = j
    · subst i
      rw [ite_eq_left rfl,atj,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        mul_zero,sub_zero,sub_self,abs_zero]
      exact mul_nonneg ((norm_nonneg _).trans h) ep
    rw [ite_eq_right e,sub_zero]
    exact (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul]
      exact mul_le_mul h (small i (mem_range.mp hi) e) (norm_nonneg _) ((norm_nonneg _).trans h))
  have h := (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum term)
  rw [sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_range.mpr jm),
    sum_const,card_range,nsmul_eq_mul,← mul_assoc] at h
  exact h

theorem real_deviation (f : ℕ → ℂ) (q : ℕ → ℝ) (jm : j < m) (atj : f j = (n:ℂ))
    (small : ∀ i < m, i ≠ j → ‖f i‖ ≤ ε)
    (bound : ∀ i < m, 0 ≤ q i ∧ q i ≤ 1) (ep : 0 ≤ ε) :
    |(∑ i ∈ range m, q i*(f i).re) - q j*n| ≤ m*ε := by
  have h := deviation f (fun i => (q i:ℂ)) jm atj small
    (M:=1) (fun i hi => by rw [Complex.norm_of_nonneg (bound i hi).1]; exact (bound i hi).2) ep
  simpa only [Complex.re_ofReal_mul,Complex.ofReal_re,mul_one] using h

theorem trace_one_compression (iso : Pᴴ*P = 1) :
    trace (Pᴴ*(1:Matrix I I ℂ)*P) = ((Fintype.card J:ℝ):ℂ) := by
  rw [Matrix.mul_one,iso,Matrix.trace_one,Complex.ofReal_natCast]

omit [DecidableEq J] in
theorem moment_sum (P : Matrix I J ℂ) (A : Matrix I I ℂ) (q : ℕ → ℝ) (m : ℕ) :
    (trace (Pᴴ*(∑ i ∈ range m, q i • A^i)*P)).re =
      ∑ i ∈ range m, q i*(trace (Pᴴ*A^i*P)).re := by
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,trace_sum,
    Complex.re_sum,trace_smul,Complex.smul_re,smul_eq_mul]

omit [DecidableEq J] in
theorem moment_left (P : Matrix I J ℂ) (A X : Matrix I I ℂ) (q : ℕ → ℝ) (m : ℕ) :
    (trace (Pᴴ*(X*(∑ i ∈ range m, q i • A^i))*P)).re =
      ∑ i ∈ range m, q i*(trace (Pᴴ*(X*A^i)*P)).re := by
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,trace_sum,
    Complex.re_sum,trace_smul,Complex.smul_re,smul_eq_mul]

omit [DecidableEq J] in
theorem moment_product (P : Matrix I J ℂ) (A X : Matrix I I ℂ) (q : ℕ → ℝ) (m : ℕ) :
    (trace ((Pᴴ*X*P)*(Pᴴ*(∑ i ∈ range m, q i • A^i)*P))).re =
      ∑ i ∈ range m, q i*(trace ((Pᴴ*X*P)*(Pᴴ*A^i*P))).re := by
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,trace_sum,
    Complex.re_sum,trace_smul,Complex.smul_re,smul_eq_mul]

variable (iso : Pᴴ*P = 1)
  (small : ∀ i : ℕ, 0 < i → i < m → ‖trace (Pᴴ*A^i*P)‖ ≤ (Fintype.card J:ℝ)/K^12)

include iso small in
theorem trace_estimate (mp : 0 < m) (q : ℕ → ℝ) (first : q 0 = 1)
    (bound : ∀ i < m, 0 ≤ q i ∧ q i ≤ 1) :
    |(trace (Pᴴ*(∑ i ∈ range m, q i • A^i)*P)).re - (Fintype.card J:ℝ)| ≤
      m*((Fintype.card J:ℝ)/K^12) := by
  have h := real_deviation (fun i => trace (Pᴴ*A^i*P)) q mp
    (by rw [pow_zero]; exact trace_one_compression iso)
    (fun i hi ne => small i (Nat.pos_of_ne_zero ne) hi) bound (by positivity)
  rw [first,one_mul] at h
  rw [moment_sum]
  exact h

include iso small in
theorem log_estimate (mp : 0 < m) (c : ℕ → ℂ) (b : ℝ) (first : c 0 = -(b:ℂ))
    (bound : ∀ i < m, ‖c i‖ ≤ 20*log m) :
    -(Fintype.card J:ℝ)*b - m*(20*log m)*((Fintype.card J:ℝ)/K^12) ≤
      ∑ i ∈ range m, (c i*trace (Pᴴ*A^i*P)).re := by
  have h := deviation (fun i => trace (Pᴴ*A^i*P)) c mp
    (by rw [pow_zero]; exact trace_one_compression iso)
    (fun i hi ne => small i (Nat.pos_of_ne_zero ne) hi) bound (by positivity)
  rw [first,Complex.neg_re,Complex.ofReal_re] at h
  linarith only [(abs_le.mp h).1]

end Cycle
end BabaiDiameter.LogLog.Quantum
