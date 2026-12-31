import BabaiDiameter.LogLog.QuantumTwicePart

/-! Pair the conjugation average with the average in the opposite
direction, using the ordinary trace pairing. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

def rotateMean {I Y : Type} [Fintype I] [Fintype Y] (ν : Law Y)
    (U : Y → Matrix I I ℂ) (T : Matrix I I ℂ) :=
  avg ν (fun y => (U y)ᴴ * T * U y)

namespace Twice

variable {I Y : Type} [Fintype I] [Fintype Y] (ν : Law Y) (U : Y → Matrix I I ℂ)

def forward (Q : Matrix I I ℂ) := avg ν (fun y => U y * Q * (U y)ᴴ)

def witness (c : ℂ) (T : Matrix I I ℂ) := forward ν U (part c (rotateMean ν U T))

theorem adjoint (Q T : Matrix I I ℂ) :
    (forward ν U Q * T).trace = (Q * rotateMean ν U T).trace := by
  simp only [forward,rotateMean,avg,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,
    Matrix.mul_smul,trace_sum,trace_smul]
  apply Finset.sum_congr rfl
  intro y _
  rw [Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm (U y)]
  simp only [Matrix.mul_assoc]

theorem forward_herm {Q : Matrix I I ℂ} (h : Q.IsHermitian) :
    (forward ν U Q).IsHermitian := by
  simp only [forward,IsHermitian,avg,conjTranspose_sum,conjTranspose_smul,star_trivial,
    conjTranspose_mul,conjTranspose_conjTranspose,h.eq,Matrix.mul_assoc]

theorem witness_herm (c : ℂ) (T : Matrix I I ℂ) : (witness ν U c T).IsHermitian :=
  forward_herm ν U (herm _ _)

theorem witness_value (c : ℂ) (T : Matrix I I ℂ) :
    (witness ν U c T * part c T).trace.re =
      (part c (rotateMean ν U T) * (c • rotateMean ν U T)).trace.re := by
  rw [pairing (witness_herm ν U c T),Matrix.mul_smul,trace_smul,witness,adjoint,
    Matrix.mul_smul,trace_smul]

variable [DecidableEq I] {U} (unit : ∀ y, U y ∈ unitaryGroup I ℂ)
include unit

theorem rotate_op {T : Matrix I I ℂ} (h : T.opNorm ≤ 1) : (rotateMean ν U T).opNorm ≤ 1 := by
  apply opNorm_sum_smul_le (fun y _ => ν.mass_nonneg y) ν.sum_mass
  intro y _
  rw [opNorm_mul_unitary _ (unit y),opNorm_unitary_mul
    (show (U y)ᴴ ∈ unitaryGroup I ℂ from Unitary.star_mem (unit y))]
  exact h

theorem forward_op {Q : Matrix I I ℂ} (h : Q.opNorm ≤ 1) : (forward ν U Q).opNorm ≤ 1 := by
  apply opNorm_sum_smul_le (fun y _ => ν.mass_nonneg y) ν.sum_mass
  intro y _
  rw [opNorm_mul_unitary _ (show (U y)ᴴ ∈ unitaryGroup I ℂ from Unitary.star_mem (unit y)),
    opNorm_unitary_mul (unit y)]
  exact h

theorem witness_op {c : ℂ} (hc : ‖c‖ = 1) {T : Matrix I I ℂ} (h : T.opNorm ≤ 1) :
    (witness ν U c T).opNorm ≤ 1 :=
  forward_op ν unit (op hc (rotate_op ν unit h))

end Twice
end BabaiDiameter.LogLog.Quantum
