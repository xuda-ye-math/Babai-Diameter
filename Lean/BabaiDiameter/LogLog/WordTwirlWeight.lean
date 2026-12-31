import BabaiDiameter.LogLog.QuantumSupplyOrdered

/-! Positive contraction associated to a unitary with trace deficit. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Vtlean.NonVN
open scoped ComplexOrder MatrixOrder Classical

namespace WordTwirl

variable {I : Type} [Fintype I] [DecidableEq I] {U : Matrix I I ℂ}

def weight (U : Matrix I I ℂ) : Matrix I I ℂ := (1/4:ℝ) • ((1-U)ᴴ*(1-U))

theorem diff_norm (unit : U ∈ unitaryGroup I ℂ) : (1-U).opNorm ≤ 2 :=
  (opNorm_sub_le _ _).trans ((add_le_add opNorm_one_le
    (opNorm_le_one_of_unitary unit)).trans_eq (by norm_num))

theorem weight_norm (unit : U ∈ unitaryGroup I ℂ) : (weight U).opNorm ≤ 1 := by
  rw [weight,opNorm_real_smul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
  have le := (opNorm_mul_le (1-U)ᴴ (1-U)).trans (mul_le_mul
    ((opNorm_conjTranspose _).trans_le (diff_norm unit)) (diff_norm unit)
    (opNorm_nonneg _) (by norm_num))
  linarith only [le]

theorem weight_mul (unit : U ∈ unitaryGroup I ℂ) (E : Matrix I I ℂ) :
    (weight U*E).opNorm ≤ ((1-U)*E).opNorm := by
  rw [weight,Matrix.smul_mul,Matrix.mul_assoc,opNorm_real_smul,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
  have le := (opNorm_mul_le (1-U)ᴴ ((1-U)*E)).trans (mul_le_mul_of_nonneg_right
    ((opNorm_conjTranspose _).trans_le (diff_norm unit)) (opNorm_nonneg _))
  linarith only [le,opNorm_nonneg ((1-U)*E)]

theorem weight_trace (unit : U ∈ unitaryGroup I ℂ) :
    (weight U).trace.re = ((Fintype.card I:ℝ)-U.trace.re)/2 := by
  have t : Uᴴ*U = 1 := unit.1
  rw [weight,trace_smul,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    conjTranspose_sub,conjTranspose_one,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
    Matrix.mul_one,t,trace_sub,trace_sub,trace_sub,Matrix.trace_one,trace_conjTranspose,
    Complex.star_def,Complex.sub_re,Complex.sub_re,Complex.sub_re,Complex.conj_re,Complex.natCast_re]
  ring

end WordTwirl

theorem weight_spec {I : Type} [Fintype I] [DecidableEq I] {U : Matrix I I ℂ}
    (unit : U ∈ unitaryGroup I ℂ) (gap : ‖U.trace‖ ≤ (1-1/10^242)*Fintype.card I) :
    0 ≤ WordTwirl.weight U ∧ (WordTwirl.weight U).opNorm ≤ 1 ∧
      (Fintype.card I:ℝ)/10^243 ≤ (WordTwirl.weight U).trace.re ∧
      ∀ E : Matrix I I ℂ, (WordTwirl.weight U*E).opNorm ≤ ((1-U)*E).opNorm := by
  refine ⟨smul_nonneg (by norm_num : (0:ℝ) ≤ 1/4)
    (posSemidef_conjTranspose_mul_self (1-U)).nonneg,
    WordTwirl.weight_norm unit,?_,WordTwirl.weight_mul unit⟩
  rw [WordTwirl.weight_trace unit]
  linarith only [Complex.re_le_norm U.trace,gap,Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]

end BabaiDiameter.LogLog.Quantum
