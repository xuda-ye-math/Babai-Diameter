import BabaiDiameter.LogLog.QuantumCommonClose

/-! A test of large mass remains large on average against any positive
contraction with enough trace. Its compression has a block expansion. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Common

variable {I : Type} [Fintype I] {k : ℕ}
  {Q : Matrix (Fin k × I) (Fin k × I) ℂ} {X : Fin k → Matrix I I ℂ}
  {B U : Matrix I I ℂ} {C η u : ℝ}

def pullback (X : Fin k → Matrix I I ℂ) (Q : Matrix (Fin k × I) (Fin k × I) ℂ) :=
  (commonIsometry X)ᴴ * Q * commonIsometry X

theorem expansion (X : Fin k → Matrix I I ℂ) (Q : Matrix (Fin k × I) (Fin k × I) ℂ)
    (B : Matrix I I ℂ) :
    (B * pullback X Q).trace.re =
      (k:ℝ)⁻¹ * ∑ b, ∑ a, ((X b)ᴴ * block Q b a * X a * B).trace.re := by
  have h : (B * pullback X Q).trace =
      (Q * (commonIsometry X * B * (commonIsometry X)ᴴ)).trace := by
    rw [pullback,trace_mul_comm,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm (commonIsometry X)ᴴ]
    simp only [Matrix.mul_assoc]
  rw [h,← trace_right,right_as_sum,Common.right]
  simp only [block_mul,block_product,Matrix.mul_smul,trace_sum,trace_smul,Complex.re_sum,
    Complex.smul_re,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (X b)ᴴ]
  simp only [Matrix.mul_assoc]

theorem pull_trace (X : Fin k → Matrix I I ℂ) (Q : Matrix (Fin k × I) (Fin k × I) ℂ) :
    (commonOmega X * Q).trace.re = (Fintype.card I:ℝ)⁻¹ * (pullback X Q).trace.re := by
  rw [commonOmega,Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul,
    Matrix.mul_assoc,trace_mul_comm,pullback]

variable [DecidableEq I] [NeZero k]

theorem compare (ub : Q ≤ 1) (ux : ∀ a, X a ∈ unitaryGroup I ℂ) (le : B ≤ 1) :
    B.trace.re + (pullback X Q).trace.re - Fintype.card I ≤ (B * pullback X Q).trace.re := by
  have l : pullback X Q ≤ 1 := by
    apply (conjTranspose_mul_mul_le ub (commonIsometry X)).trans_eq
    rw [Matrix.mul_one,common_isometry ux]
  have t := (Matrix.le_iff.mp l).re_trace_mul_le_of_le le
  rw [Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,trace_sub,trace_sub,trace_mul_comm,
    RCLike.re_to_complex,RCLike.re_to_complex,Complex.sub_re,Complex.sub_re,Matrix.trace_one,
    Complex.natCast_re] at t
  linarith only [t]

variable [Nonempty I]

theorem lower (ux : ∀ a, X a ∈ unitaryGroup I ℂ) (hu : U ∈ unitaryGroup I ℂ)
    (le : B ≤ 1) (mass : (Fintype.card I:ℝ)/C ≤ B.trace.re)
    (ub : Q ≤ 1) (test : 1-2*η ≤ (Q * commonOmega X).trace.re)
    (comm : (Q * hat U - hat U * Q).opNorm ≤ u) :
    (Fintype.card I:ℝ)*(1/C - 2*η - u) ≤
      (B * pullback X (hat U * Q * (hat U)ᴴ)).trace.re := by
  have uh : hat (κ:=Fin k) U ∈ unitaryGroup _ ℂ := hat_unitary hu
  have h := (common_state ux).test_diff (comm_conj uh comm)
  rw [trace_mul_comm] at test
  have t : 1-2*η-u ≤ (commonOmega X * (hat U * Q * (hat U)ᴴ)).trace.re := by
    linarith only [test,h]
  rw [pull_trace,le_inv_mul_iff₀ (by positivity)] at t
  have b : hat (κ:=Fin k) U * Q * (hat U)ᴴ ≤ 1 := by
    apply (mul_mul_conjTranspose_le ub _).trans_eq
    rw [Matrix.mul_one]
    exact mem_unitaryGroup_iff.mp uh
  apply le_trans _ (compare b ux le)
  rw [mul_sub,mul_sub,← mul_div_assoc,mul_one]
  linarith only [t,mass]

end Common
end BabaiDiameter.LogLog.Quantum
