import BabaiDiameter.LogLog.QuantumCommonIsometry

/-! The extra label register embeds the maximally mixed state without
changing its nonzero eigenvalues. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {k : ℕ} [NeZero k] {X : Fin k → Matrix I I ℂ}
  (ux : ∀ a, X a ∈ unitaryGroup I ℂ)
include ux

theorem common_state : State (commonOmega X) := by
  refine ⟨(posSemidef_self_mul_conjTranspose _).smul (by positivity),?_⟩
  rw [commonOmega,trace_smul,trace_mul_comm,common_isometry ux,Matrix.trace_one,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,inv_mul_cancel₀]
  exact_mod_cast Fintype.card_pos.ne'

omit [Nonempty I] in
theorem common_le :
    commonOmega X ≤ (Fintype.card I:ℝ)⁻¹ • (1:Matrix (Fin k × I) (Fin k × I) ℂ) := by
  have p := Matrix.mul_conjTranspose_le_smul_one (X:=commonIsometry X) zero_le_one
    (by rw [common_isometry ux,one_smul])
  rw [one_smul] at p
  exact smul_le_smul_of_nonneg_left p (by positivity : 0 ≤ (Fintype.card I:ℝ)⁻¹)

theorem common_entropy : entropy (commonOmega X) = Real.log (Fintype.card I) := by
  let V := commonIsometry X
  let c := (Fintype.card I:ℝ)⁻¹
  have eq : entropy (c • (V * Vᴴ)) = entropy (c • (Vᴴ * V)) := by
    have h := entropy_eq_sum ((isDiagonalization_singularValues_sq Vᴴ).smul c)
    rw [conjTranspose_conjTranspose] at h
    rw [h,entropy_eq_sum ((isDiagonalization_singularValues_sq V).smul c)]
    exact sum_singularValues_conjTranspose V (fun t => Real.negMulLog (c*t^2)) (by simp)
  rw [show Vᴴ*V=1 from common_isometry ux] at eq
  exact eq.trans ((congrArg entropy (card_smul I).symm).trans (flat_entropy I))

end BabaiDiameter.LogLog.Quantum
