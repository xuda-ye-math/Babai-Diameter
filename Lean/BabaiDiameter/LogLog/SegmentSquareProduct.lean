import BabaiDiameter.LogLog.SegmentSquareUpper

/-! The scalar part squares under independent products. For the positive
error, a contraction estimate on one factor suffices. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Matrix Real Finset Quantum
open scoped Classical ComplexOrder MatrixOrder commutatorElement

namespace Squares

variable {I X Y : Type}
variable [Fintype I] [DecidableEq I] {A B : Matrix I I ℂ} {c b : ℝ}

def quad (A : Matrix I I ℂ) := A*Aᴴ

omit [DecidableEq I] in
theorem quad_nonneg (A : Matrix I I ℂ) : 0 ≤ quad A :=
  nonneg_iff_posSemidef.mpr (posSemidef_self_mul_conjTranspose A)

omit [DecidableEq I] in
theorem quad_mul (A B : Matrix I I ℂ) : quad (A*B) = A*quad B*Aᴴ := by
  simp only [quad,conjTranspose_mul,Matrix.mul_assoc]

theorem quad_unit_right (A : Matrix I I ℂ) (h : B ∈ unitaryGroup I ℂ) :
    quad (A*B) = quad A := by
  have e : quad B = 1 := mem_unitaryGroup_iff.mp h
  rw [quad_mul,e,Matrix.mul_one]
  rfl

theorem error_trace (hp : 0 ≤ B) (op : A.opNorm ≤ 2) :
    (A*B*Aᴴ).trace.re ≤ 4*B.trace.re := by
  have sq := (opNorm_le_iff_conjTranspose_mul_self_le (by norm_num : (0:ℝ) ≤ 2)).mp op
  have h := (nonneg_iff_posSemidef.mp hp).re_trace_mul_le_of_le sq
  rw [Matrix.mul_smul,Matrix.mul_one,trace_smul,RCLike.re_to_complex,
    RCLike.re_to_complex,Complex.smul_re,smul_eq_mul,show (2:ℝ)^2 = 4 by norm_num] at h
  rw [trace_mul_cycle,trace_mul_comm]
  exact h

theorem Upper.product {μ : Law X} {ν : Law Y} {D : X → Matrix I I ℂ} {F : Y → Matrix I I ℂ}
    (h : Upper (mean μ fun i => quad (D i)) c b)
    (k : Upper (mean ν fun j => quad (F j)) c b)
    (cn : 0 ≤ c) (op : ∀ i ∈ μ.support, (D i).opNorm ≤ 2) :
    Upper (mean μ fun i => mean ν fun j => quad (D i*F j)) (c*c) (c*b+4*b) := by
  obtain ⟨Z,p,tr,le⟩ := k
  let R (i : X) := D i * Z * (D i)ᴴ
  have pr : 0 ≤ mean μ R := mean_pos μ fun i _ =>
    nonneg_iff_posSemidef.mpr ((nonneg_iff_posSemidef.mp p).mul_mul_conjTranspose_same _)
  have t : (mean μ R).trace.re ≤ 4*b := by
    rw [mean_trace]
    exact μ.ex_le_const_support fun i hi =>
      (error_trace p (op i hi)).trans (mul_le_mul_of_nonneg_left tr (by norm_num))
  have r : Upper (mean μ R) 0 (4*b) := ⟨_,pr,t,by rw [zero_smul,zero_add]⟩
  have bound := (h.mul cn).add r
  rw [add_zero] at bound
  apply bound.lower
  rw [← mean_smul,← mean_add]
  apply mean_mono
  intro i _
  simp only [quad_mul,mean_conj]
  apply (mul_mul_conjTranspose_le le (D i)).trans_eq
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,Matrix.smul_mul]
  rfl

end Squares
end BabaiDiameter.LogLog.Bridge
