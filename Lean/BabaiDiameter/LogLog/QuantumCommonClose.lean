import BabaiDiameter.LogLog.QuantumCommonState

/-! If a suffix letter nearly commutes with every test, it nearly
preserves the state on the common register. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Common

variable {I : Type} [Fintype I] {k : ℕ}

theorem frobenius (X : Fin k → Matrix I I ℂ) :
    (commonIsometry X).frobeniusNorm^2 =
      (k:ℝ)⁻¹ * ∑ a, (X a).frobeniusNorm^2 := by
  rw [frobeniusNorm_sq_eq_re_trace,gram,trace_smul,RCLike.re_to_complex,
    Complex.smul_re,smul_eq_mul,trace_sum,Complex.re_sum]
  simp only [frobeniusNorm_sq_eq_re_trace,RCLike.re_to_complex]

variable [Nonempty I] [NeZero k]

theorem close_norm {X : Fin k → Matrix I I ℂ} {δ : ℝ} (h : ∀ a, (X a).opNorm ≤ δ) :
    ((Real.sqrt (Fintype.card I))⁻¹ • commonIsometry X).frobeniusNorm ≤ δ := by
  have p : 0 ≤ δ := (opNorm_nonneg _).trans (h 0)
  apply le_of_sq_le_sq _ p
  rw [frobeniusNorm_real_smul,mul_pow,sq_abs,inv_pow,Real.sq_sqrt (by positivity),frobenius]
  have g (a : Fin k) : (X a).frobeniusNorm^2 ≤ δ^2 * (Fintype.card I:ℝ) := by
    have t := (frobeniusNorm_le_opNorm_mul_sqrt_card (X a)).trans
      (mul_le_mul_of_nonneg_right (h a) (Real.sqrt_nonneg _))
    apply (pow_le_pow_left₀ (frobeniusNorm_nonneg _) t 2).trans_eq
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => g a)
      (by positivity : 0 ≤ (k:ℝ)⁻¹)) (by positivity : 0 ≤ (Fintype.card I:ℝ)⁻¹)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have pk : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  field_simp

omit [Nonempty I] [NeZero k] in
theorem outer (V : Matrix (Fin k × I) I ℂ) :
    ((Real.sqrt (Fintype.card I))⁻¹ • V) * ((Real.sqrt (Fintype.card I))⁻¹ • V)ᴴ =
      (Fintype.card I:ℝ)⁻¹ • (V * Vᴴ) := by
  rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ← mul_inv,Real.mul_self_sqrt (by positivity)]

end Common

variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {k : ℕ} [NeZero k]
  {X : Fin k → Matrix I I ℂ}

theorem common_close (ux : ∀ a, X a ∈ unitaryGroup I ℂ)
    {Z : Matrix I I ℂ} (hz : Z ∈ unitaryGroup I ℂ)
    {δ : ℝ} (comm : ∀ a, (Z * X a - X a * Z).opNorm ≤ δ) :
    (hat (κ:=Fin k) Z * commonOmega X * (hat Z)ᴴ - commonOmega X).traceNorm ≤ 2*δ := by
  let V := commonIsometry X
  let L := (Real.sqrt (Fintype.card I))⁻¹ • (hat (κ:=Fin k) Z * V)
  let R := (Real.sqrt (Fintype.card I))⁻¹ • (V * Z)
  have h : L * Lᴴ = hat (κ:=Fin k) Z * commonOmega X * (hat Z)ᴴ := by
    unfold L V
    rw [Common.outer,conjTranspose_mul,commonOmega,Matrix.mul_smul,Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  have r : R * Rᴴ = commonOmega X := by
    unfold R V
    rw [Common.outer,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Z,
      show Z * Zᴴ = 1 from mem_unitaryGroup_iff.mp hz,Matrix.mul_one]
    rfl
  have sl : State (L*Lᴴ) := by rw [h]; exact (common_state ux).conj (hat_unitary hz)
  have sr : State (R*Rᴴ) := by rw [r]; exact common_state ux
  rw [← h,← r]
  apply (gram_distance sl sr).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold L R V
  rw [← smul_sub,Common.left,Common.right,Common.sub]
  exact Common.close_norm comm

end BabaiDiameter.LogLog.Quantum
