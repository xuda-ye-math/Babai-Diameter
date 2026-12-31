import BabaiDiameter.LogLog.QuantumChainEntropy
import BabaiDiameter.LogLog.QuantumQuotientModel

/-! A test undoing right multiplication by a known prefix before
measuring the normalized trace coefficient of a conjugation. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Chain

variable {I : Type} [Fintype I] [DecidableEq I] {P X U Z : Matrix I I ℂ} {ε : ℝ}

def undo (P : Matrix I I ℂ) := (1:Matrix I I ℂ) ⊗ₖ Pᴴᵀ

def probe (P X : Matrix I I ℂ) := (undo P)ᴴ * sharp X * undo P

theorem probe_op (hp : P ∈ unitaryGroup I ℂ) (hx : X ∈ unitaryGroup I ℂ) :
    (probe P X).opNorm ≤ 1 := by
  have h : undo P ∈ unitaryGroup (I × I) ℂ :=
    kron_unitary (unitaryGroup I ℂ).one_mem (transpose_mem_unitaryGroup_iff.mpr (Unitary.star_mem hp))
  exact opNorm_le_one_of_unitary ((unitaryGroup _ ℂ).mul_mem
    ((unitaryGroup _ ℂ).mul_mem (Unitary.star_mem h) (sharp_unitary hx)) h)

theorem probe_trace (P X U : Matrix I I ℂ) :
    (pure U * probe P X).trace = (pure (U * Pᴴ) * sharp X).trace := by
  rw [probe,pure_right,trace_mul_cycle']
  simp only [undo,Matrix.mul_assoc]

variable [Nonempty I]

theorem probe_error (hp : P ∈ unitaryGroup I ℂ) (hx : X ∈ unitaryGroup I ℂ)
    (hu : U ∈ unitaryGroup I ℂ) (hz : Z ∈ unitaryGroup I ℂ)
    (approx : (U-Z*P).opNorm ≤ ε) :
    |(pure U * probe P X).trace.re - (pure Z * sharp X).trace.re| ≤ 2*ε := by
  have h : (U * Pᴴ - Z).opNorm ≤ ε := by
    have t := (opNorm_mul_le_left (U-Z*P)
      ((opNorm_conjTranspose P).trans_le (opNorm_le_one_of_unitary hp))).trans approx
    rw [Matrix.sub_mul,Matrix.mul_assoc,show P*Pᴴ = 1 from mem_unitaryGroup_iff.mp hp,
      Matrix.mul_one] at t
    exact t
  have u : U * Pᴴ ∈ unitaryGroup I ℂ := (unitaryGroup I ℂ).mul_mem hu (Unitary.star_mem hp)
  rw [probe_trace,← Complex.sub_re,← trace_sub,← Matrix.sub_mul,trace_mul_comm]
  exact (Complex.abs_re_le_norm _).trans
    ((norm_trace_mul_le_traceNorm (opNorm_le_one_of_unitary (sharp_unitary hx)) _).trans
      ((pure_distance u hz).trans (mul_le_mul_of_nonneg_left h (by norm_num))))

theorem trivial_coeff (approx : (1 - Uᴴ * (X * U * Xᴴ)).opNorm ≤ ε) :
    1-ε ≤ (pure U * sharp X).trace.re := by
  have h := (trace_bound _).trans
    (mul_le_mul_of_nonneg_left approx (Nat.cast_nonneg _))
  rw [trace_sub,Matrix.trace_one] at h
  rw [pure_sharp_trace]
  let z := (Uᴴ * (X * U * Xᴴ)).trace
  have hd : (Fintype.card I:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have t : ‖1 - (Fintype.card I:ℂ)⁻¹ * z‖ ≤ ε := by
    have eq : 1 - (Fintype.card I:ℂ)⁻¹ * z =
        (Fintype.card I:ℂ)⁻¹ * ((Fintype.card I:ℂ) - z) := by rw [mul_sub,inv_mul_cancel₀ hd]
    rw [eq,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity)]
    exact h
  have q := (Complex.re_le_norm _).trans t
  rw [Complex.sub_re,Complex.one_re] at q
  exact sub_le_comm.mp q

end Chain
end BabaiDiameter.LogLog.Quantum
