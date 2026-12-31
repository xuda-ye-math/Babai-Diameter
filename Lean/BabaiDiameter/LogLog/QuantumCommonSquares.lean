import BabaiDiameter.LogLog.QuantumCommonAverage

/-! The test blocks have total squared Hilbert–Schmidt norm bounded by
the trace of the test. The conjugation averages supply the other sum. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Common

variable {I : Type} [Fintype I] {k : ℕ}
  {Q : Matrix (Fin k × I) (Fin k × I) ℂ} {X : Fin k → Matrix I I ℂ}
  {B U : Matrix I I ℂ} {C η u : ℝ}

variable [DecidableEq I]

theorem block_square (pos : 0 ≤ Q) (ub : Q ≤ 1) :
    ∑ b, ∑ a, (block Q b a).frobeniusNorm^2 ≤ Q.trace.re := by
  have h := nonneg_iff_posSemidef.mp pos
  have eq : ∑ b, ∑ a, (block Q b a).frobeniusNorm^2 = (Q * Qᴴ).trace.re := by
    rw [← trace_right,right_as_sum]
    simp only [block_mul,block_adjoint,trace_sum,Complex.re_sum,gram_frobenius]
  rw [eq,h.isHermitian.eq]
  exact re_trace_le_re_trace (h.mul_self_le ub)

theorem square_test (pos : 0 ≤ Q) (ub : Q ≤ 1)
    (small : Q.trace.re ≤ (Fintype.card I:ℝ) * Real.sqrt k)
    (D : Fin k → Fin k → Matrix I I ℂ)
    (low : ∑ b, ∑ a, (D b a).frobeniusNorm^2 ≤ 2*(k:ℝ)*Fintype.card I) :
    (∑ b, ∑ a, (block Q b a * D b a).trace.re) ≤
      Real.sqrt ((Fintype.card I:ℝ)*Real.sqrt k) * Real.sqrt (2*(k:ℝ)*Fintype.card I) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun t : Fin k × Fin k => (block Q t.1 t.2).frobeniusNorm)
    (fun t => (D t.1 t.2).frobeniusNorm)
  simp only [Fintype.sum_prod_type] at h
  apply le_trans _ (h.trans (mul_le_mul (Real.sqrt_le_sqrt ((block_square pos ub).trans small))
    (Real.sqrt_le_sqrt low) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ =>
    (Complex.re_le_norm _).trans (norm_trace_mul_le_frobeniusNorm _ _)

theorem scale_bound {k d C : ℝ} (kp : 0 < k) (dp : 0 < d) (cp : 0 < C)
    (big : 100*C ≤ Real.sqrt (Real.sqrt k)) :
    C * (Real.sqrt (d*Real.sqrt k) * Real.sqrt (2*k*d)) ≤ k*d/50 := by
  have u := (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mpr big
  rw [Real.sq_sqrt (Real.sqrt_nonneg _),mul_pow] at u
  have t := mul_le_mul_of_nonneg_right u (Real.sqrt_nonneg k)
  rw [Real.mul_self_sqrt kp.le] at t
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),div_pow,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ k*d^2),
    mul_nonneg (sq_nonneg k) (sq_nonneg d)]

theorem impossible {k d C u : ℝ} (kp : 2 ≤ k) (dp : 0 < d) (one : 1 ≤ C)
    (up : 0 ≤ u) (ku : k*C*u ≤ 1/100) (big : 100*C ≤ Real.sqrt (Real.sqrt k))
    (ineq : k * (d*(1/C - 2*(1/(10*C)) - u)) ≤
      Real.sqrt (d*Real.sqrt k) * Real.sqrt (2*k*d) + k * (k * (3*u*d))) : False := by
  have kpos : 0 < k := by linarith only [kp]
  have cpos : 0 < C := by linarith only [one]
  have h := mul_le_mul_of_nonneg_left ineq cpos.le
  have high := scale_bound kpos dp cpos big
  have one' : C*(1/C - 2*(1/(10*C)) - u) = 4/5-C*u := by field_simp; ring
  have small : C*u ≤ 1/100 := (le_mul_of_one_le_left (mul_nonneg cpos.le up)
    (by linarith only [kp] : 1 ≤ k)).trans (by rw [← mul_assoc]; exact ku)
  have good : 0 < k*d := mul_pos kpos dp
  linarith only [h,high,mul_le_mul_of_nonneg_left small good.le,
    mul_le_mul_of_nonneg_left ku good.le,congrArg (fun x => k*d*x) one',good]

end Common
end BabaiDiameter.LogLog.Quantum
