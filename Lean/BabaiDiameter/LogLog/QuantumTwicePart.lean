import BabaiDiameter.LogLog.QuantumSequential

/-! Rotating a complex test by a scalar of norm one and keeping its
Hermitian part preserves both the testing and commutator bounds. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Twice

variable {I : Type} [Fintype I] {Q T : Matrix I I ℂ} {c : ℂ}

def part (c : ℂ) (T : Matrix I I ℂ) := (1/2:ℝ) • (c • T + (c • T)ᴴ)

omit [Fintype I] in
theorem herm (c : ℂ) (T : Matrix I I ℂ) : (part c T).IsHermitian := by
  apply IsHermitian.real_smul
  rw [IsHermitian,conjTranspose_add,conjTranspose_conjTranspose,add_comm]

theorem op (hc : ‖c‖ = 1) (ht : T.opNorm ≤ 1) : (part c T).opNorm ≤ 1 := by
  have h := opNorm_add_le (c • T) (c • T)ᴴ
  rw [opNorm_conjTranspose,opNorm_smul,hc,one_mul] at h
  rw [part,opNorm_real_smul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [h,ht]

theorem pairing (hq : Q.IsHermitian) (c : ℂ) (T : Matrix I I ℂ) :
    (Q * part c T).trace.re = (Q * (c • T)).trace.re := by
  have eq : (Q * (c • T)ᴴ).trace = star (Q * (c • T)).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,hq.eq,trace_mul_comm]
  rw [part,Matrix.mul_smul,Matrix.mul_add,trace_smul,trace_add,eq,Complex.smul_re,smul_eq_mul,
    Complex.add_re,Complex.star_def,Complex.conj_re]
  ring

theorem test (hc : ‖c‖ = 1) (hq : Q.IsHermitian) (T : Matrix I I ℂ) :
    ‖(Q * part c T).trace‖ ≤ ‖(Q*T).trace‖ := by
  rw [trace_real hq (herm c T),pairing hq]
  apply (Complex.abs_re_le_norm _).trans_eq
  rw [Matrix.mul_smul,trace_smul,norm_smul,hc,one_mul]

theorem commutator (hc : ‖c‖ = 1) (hq : Q.IsHermitian) (T : Matrix I I ℂ) :
    (Q * part c T - part c T * Q).opNorm ≤ (Q*T-T*Q).opNorm := by
  have h : (Q * (c • T) - (c • T) * Q).opNorm = (Q*T-T*Q).opNorm := by
    rw [Matrix.mul_smul,Matrix.smul_mul,← smul_sub,opNorm_smul,hc,one_mul]
  have h' : (Q * (c • T)ᴴ - (c • T)ᴴ * Q).opNorm = (Q*T-T*Q).opNorm := by
    rw [← opNorm_conjTranspose,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,hq.eq,opNorm_sub_comm]
    exact h
  rw [part,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,Matrix.mul_add,Matrix.add_mul,
    add_sub_add_comm,opNorm_real_smul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have b := opNorm_add_le (Q * (c • T) - (c • T) * Q) (Q * (c • T)ᴴ - (c • T)ᴴ * Q)
  rw [h,h'] at b
  linarith only [b]

theorem square (Q : Matrix I I ℂ) :
    (part 1 Q * ((1:ℂ) • Q)).trace.re +
      (part Complex.I Q * (Complex.I • Q)).trace.re = Q.frobeniusNorm^2 := by
  rw [frobeniusNorm_sq_eq_re_trace,RCLike.re_to_complex]
  simp only [part,one_smul,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,
    trace_smul,trace_add,Complex.smul_re,smul_eq_mul,Complex.add_re,Complex.mul_re,
    Complex.smul_im,Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

end Twice
end BabaiDiameter.LogLog.Quantum
