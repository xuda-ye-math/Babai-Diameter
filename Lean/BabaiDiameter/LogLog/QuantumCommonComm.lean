import BabaiDiameter.LogLog.QuantumCommonLower

/-! Moving the adjoint of a test letter through a block of the rotated
observable incurs one commutation error and two rotation errors. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Common

variable {I : Type} [Fintype I] {k : ℕ}
  {Q : Matrix (Fin k × I) (Fin k × I) ℂ} {X : Fin k → Matrix I I ℂ}
  {B U : Matrix I I ℂ} {C η u : ℝ}
  [DecidableEq I]

private theorem move {D M V : Matrix I I ℂ} (hv : V ∈ unitaryGroup I ℂ)
    (close : (D-M).opNorm ≤ u) (comm : (D*V-V*D).opNorm ≤ u) :
    (Vᴴ*M - M*Vᴴ).opNorm ≤ 3*u := by
  have adj : Vᴴ ∈ unitaryGroup I ℂ := Unitary.star_mem hv
  have h := commutator_adjoint hv comm
  rw [opNorm_sub_comm] at h
  apply (opNorm_sub_le_add_sub _ (Vᴴ*D) _).trans
  apply (add_le_add le_rfl (opNorm_sub_le_add_sub _ (D*Vᴴ) _)).trans
  rw [← Matrix.mul_sub,opNorm_unitary_mul adj,opNorm_sub_comm M D,← Matrix.sub_mul,
    opNorm_mul_unitary _ adj]
  linarith only [close,h]

theorem slide (ux : ∀ a, X a ∈ unitaryGroup I ℂ) (hu : U ∈ unitaryGroup I ℂ)
    (cx : ∀ a, (Q * hat (X a) - hat (X a) * Q).opNorm ≤ u)
    (cy : (Q * hat U - hat U * Q).opNorm ≤ u)
    (b a : Fin k) :
    let M := block (hat U * Q * (hat U)ᴴ) b a
    ((X b)ᴴ * M - M * (X b)ᴴ).opNorm ≤ 3*u := by
  have r := comm_conj (hat_unitary hu) cy
  have t := (block_norm _ b a).trans r
  rw [block_sub] at t
  exact move (ux b) t ((block_commutator Q b a (X b)).trans (cx b))

omit [DecidableEq I] in
theorem cyclic (U B : Matrix I I ℂ) (X : Fin k → Matrix I I ℂ)
    (Q : Matrix (Fin k × I) (Fin k × I) ℂ) (b a : Fin k) :
    (block (hat U * Q * (hat U)ᴴ) b a * (X b)ᴴ * X a * B).trace =
    (block Q b a * (Uᴴ * ((X b)ᴴ * X a * B) * U)).trace := by
  rw [← hat_adjoint,hat,hat,block_kron_right,block_kron_left]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm U]
  simp only [Matrix.mul_assoc]

theorem term (ux : ∀ a, X a ∈ unitaryGroup I ℂ) (hu : U ∈ unitaryGroup I ℂ)
    (cx : ∀ a, (Q * hat (X a) - hat (X a) * Q).opNorm ≤ u)
    (cy : (Q * hat U - hat U * Q).opNorm ≤ u)
    (op : B.opNorm ≤ 1) (b a : Fin k) :
    ((X b)ᴴ * block (hat U * Q * (hat U)ᴴ) b a * X a * B).trace.re ≤
      (block Q b a * (Uᴴ * ((X b)ᴴ * X a * B) * U)).trace.re +
        3*u*Fintype.card I := by
  rw [← cyclic,← sub_le_iff_le_add',← Complex.sub_re,← trace_sub,
    ← Matrix.sub_mul,← Matrix.sub_mul]
  apply (Complex.re_le_norm _).trans
  apply (trace_le _).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (opNorm_mul_le_left _ op).trans
  rw [opNorm_mul_unitary _ (ux a)]
  exact slide ux hu cx cy b a

end Common
end BabaiDiameter.LogLog.Quantum
