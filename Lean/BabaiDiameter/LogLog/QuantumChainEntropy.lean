import BabaiDiameter.LogLog.QuantumTest

/-! A split distinguished by the real part of a unitary test increases
the entropy. The estimate is uniform in the entropy of either child. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Chain

variable {J : Type} [Fintype J] [DecidableEq J]
  {A B L : Matrix J J ℂ} {γ : ℝ}

omit [DecidableEq J] in
theorem test_re (s : State A) (L : Matrix J J ℂ) :
    (A * ((1/2:ℝ) • (L+Lᴴ))).trace.re = (A*L).trace.re := by
  have a : (A*Lᴴ).trace = star (A*L).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,s.1.isHermitian.eq,trace_mul_comm]
  rw [Matrix.mul_smul,Matrix.mul_add,trace_smul,trace_add,a,Complex.smul_re,smul_eq_mul,
    Complex.add_re,Complex.star_def,Complex.conj_re]
  ring

private theorem contraction_moment (s : State A) (op : L.opNorm ≤ 1) :
    (A * (L*L)).trace.re ≤ 1 := by
  rw [trace_mul_comm]
  exact (Complex.re_le_norm _).trans
    ((norm_trace_mul_le_traceNorm (opNorm_mul_le_one op op) _).trans_eq s.traceNorm_eq)

theorem split_gain (a : State A) (b : State B) (op : L.opNorm ≤ 1) (lo : 0 < γ)
    (sep : γ/2 ≤ (A*L).trace.re - (B*L).trace.re) :
    γ^2 ≤ 5000 * (entropy ((1/2:ℝ) • (A+B)) - (entropy A + entropy B)/2) := by
  let T := (1/2:ℝ) • (L+Lᴴ)
  have herm : T.IsHermitian := by
    unfold T
    apply IsHermitian.real_smul
    rw [IsHermitian,conjTranspose_add,conjTranspose_conjTranspose,add_comm]
  have ot : T.opNorm ≤ 1 := by
    unfold T
    rw [opNorm_real_smul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    have h := opNorm_add_le L Lᴴ
    rw [opNorm_conjTranspose] at h
    linarith only [h,op]
  obtain ⟨m,sa,sb⟩ := fair a b
  have left := second_moment a m sa herm (contraction_moment a ot)
    (contraction_moment m ot) (γ/4)
  have h : γ/4 ≤ (A*T).trace.re - (((1/2:ℝ) • (A+B))*T).trace.re := by
    rw [Matrix.smul_mul,Matrix.add_mul,trace_smul,trace_add,Complex.smul_re,Complex.add_re,
      smul_eq_mul]
    unfold T
    rw [test_re a,test_re b]
    linarith only [sep]
  rw [fair_info]
  linarith only [left,mul_le_mul_of_nonneg_left h lo.le,rel_nonneg b m sb,sq_nonneg γ]

end Chain
end BabaiDiameter.LogLog.Quantum
