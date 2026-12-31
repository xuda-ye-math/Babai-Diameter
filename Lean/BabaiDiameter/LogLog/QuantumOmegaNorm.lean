import BabaiDiameter.LogLog.QuantumTwirl

/-! Covariance and trace distance estimates for the coherent state. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem left_distance (ρ σ : Matrix (κ × ι) (κ × ι) ℂ) :
    (leftMarginal ρ - leftMarginal σ).traceNorm ≤ (ρ - σ).traceNorm := by
  apply traceNorm_le_iff.mpr
  intro Q h
  rw [Matrix.mul_sub,trace_sub,← trace_left,← trace_left,← trace_sub,← Matrix.mul_sub]
  exact re_trace_mul_le_traceNorm ((opNorm_kronecker_one_le _).trans h) _

theorem omega_distance [Nonempty κ] {X : κ → Matrix ι ι ℂ}
    (ux : ∀ a, X a ∈ unitaryGroup ι ℂ) (ρ σ : Matrix (ι × ι) (ι × ι) ℂ) :
    (omegaState X ρ - omegaState X σ).traceNorm ≤ (ρ - σ).traceNorm := by
  rw [omegaState,omegaState]
  apply (left_distance _ _).trans_eq
  rw [← Matrix.sub_mul,← Matrix.mul_sub,traceNorm_isometry_conj (coherent_isometry ux)]

theorem omega_covariance (X : κ → Matrix ι ι ℂ) (ρ : Matrix (ι × ι) (ι × ι) ℂ)
    {U : Matrix ι ι ℂ} (hu : U ∈ unitaryGroup ι ℂ) :
    omegaState (fun a => Uᴴ * X a * U) ρ =
      (hat U)ᴴ * omegaState X (sharp U * ρ * (sharp U)ᴴ) * hat U := by
  have ex (Q : Matrix (κ × ι) (κ × ι) ℂ) :
      trace (Q * omegaState (fun a => Uᴴ * X a * U) ρ) =
      trace (Q * ((hat U)ᴴ * omegaState X (sharp U * ρ * (sharp U)ᴴ) * hat U)) := by
    rw [← compressed_trace,compressed_conj _ _ hu,← Matrix.mul_assoc,trace_mul_comm,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,compressed_trace]
    rw [hat,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm]
    simp only [Matrix.mul_assoc]
  ext i j
  simpa only [trace_single_mul,one_smul] using ex (single j i 1)

theorem distance_conj_adj {U : Matrix ι ι ℂ} (hu : U ∈ unitaryGroup ι ℂ)
    (ρ σ : Matrix ι ι ℂ) :
    (Uᴴ * ρ * U - Uᴴ * σ * U).traceNorm ≤ (ρ - σ).traceNorm := by
  simpa only [conjTranspose_conjTranspose] using
    distance_conj (show Uᴴ ∈ unitaryGroup ι ℂ from Unitary.star_mem hu) ρ σ

theorem rotation_distance {U V ρ : Matrix ι ι ℂ} (hu : U ∈ unitaryGroup ι ℂ)
    (hv : V ∈ unitaryGroup ι ℂ) (h : State ρ) :
    (Uᴴ * ρ * U - Vᴴ * ρ * V).traceNorm ≤ 2 * (U - V).opNorm := by
  apply (traceNorm_sub_le_add_sub _ (Vᴴ * ρ * U) _).trans
  rw [← Matrix.sub_mul,← Matrix.sub_mul,← conjTranspose_sub,← Matrix.mul_sub,two_mul]
  apply add_le_add
  · apply (traceNorm_mul_le_mul_opNorm _ _).trans
    apply (mul_le_of_le_one_right (traceNorm_nonneg _) (opNorm_le_one_of_unitary hu)).trans
    apply (traceNorm_mul_le_opNorm_mul _ _).trans_eq
    rw [opNorm_conjTranspose,h.traceNorm_eq,mul_one]
  · apply (traceNorm_mul_le_mul_opNorm _ _).trans
    apply mul_le_of_le_one_left (opNorm_nonneg _)
    apply (traceNorm_mul_le_opNorm_mul _ _).trans
    rw [h.traceNorm_eq,mul_one,opNorm_conjTranspose]
    exact opNorm_le_one_of_unitary hv

end BabaiDiameter.LogLog.Quantum
