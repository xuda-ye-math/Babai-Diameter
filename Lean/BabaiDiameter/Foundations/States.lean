import Shared.LinearAlgebra.TraceNorm

/-! States for the ordinary trace and the unnormalized Hilbert–Schmidt norm. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Finset
open scoped ComplexOrder Matrix.Norms.L2Operator
variable {I J : Type*} [Fintype I] [Fintype J]

def states (I : Type*) [Fintype I] : Set (Matrix I I ℂ) :=
  {ρ | ρ.PosSemidef ∧ ρ.trace = 1}

theorem states_nonempty [Nonempty I] : (states I).Nonempty := by
  classical
  let i := Classical.arbitrary I
  let d := fun j => if j = i then (1:ℂ) else 0
  refine ⟨diagonal d, posSemidef_diagonal_iff.mpr ?_, ?_⟩
  · intro j
    unfold d
    split <;> simp
  · simp [d, trace_diagonal]

theorem states_closed : IsClosed (states I) := by
  have herm : IsClosed {ρ : Matrix I I ℂ | ρ.IsHermitian} := by
    change IsClosed {ρ : Matrix I I ℂ | star ρ = ρ}
    exact isClosed_eq continuous_star continuous_id
  have positive : IsClosed {ρ : Matrix I I ℂ | ∀ x : I → ℂ, 0 ≤ star x ⬝ᵥ ρ *ᵥ x} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_const.dotProduct
        (continuous_id.matrix_mulVec continuous_const))
  simp only [states, posSemidef_iff_dotProduct_mulVec, Set.ofPred_and]
  exact (herm.inter positive).inter (isClosed_eq continuous_id.matrix_trace continuous_const)

variable {ρ : Matrix I I ℂ}

theorem state_trace_norm [DecidableEq I] (h : ρ ∈ states I) : ρ.traceNorm = 1 := by
  classical
  rw [h.1.traceNorm_eq, h.2, RCLike.one_re]

theorem state_op_norm (h : ρ ∈ states I) : ρ.opNorm ≤ 1 := by
  classical
  exact (opNorm_le_traceNorm _).trans_eq (state_trace_norm h)

theorem states_compact : IsCompact (states I) := by
  classical
  refine (isCompact_closedBall (0 : Matrix I I ℂ) 1).of_isClosed_subset states_closed ?_
  intro ρ h
  rw [Metric.mem_closedBall, dist_zero_right, ← opNorm_eq_norm]
  exact state_op_norm h

theorem state_trace_bound (h : ρ ∈ states I) (A : Matrix I I ℂ) :
    ‖(ρ * A).trace‖ ≤ A.opNorm := by
  classical
  rw [trace_mul_comm]
  exact (norm_trace_mul_le_opNorm_mul_traceNorm _ _).trans_eq
    (by rw [state_trace_norm h, mul_one])

theorem state_trace_lipschitz (h : ρ ∈ states I) (A B : Matrix I I ℂ) :
    ‖(ρ * A).trace - (ρ * B).trace‖ ≤ (A - B).opNorm := by
  rw [← Matrix.trace_sub, ← Matrix.mul_sub]
  exact state_trace_bound h _

theorem state_factor (h : ρ ∈ states I) : ∃ γ : Matrix I I ℂ, ρ = γ * γᴴ := by
  classical
  obtain ⟨Y,hy⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp h.1
  exact ⟨Yᴴ, by rw [conjTranspose_conjTranspose, ← hy]⟩

theorem hs_norm_sq (γ : Matrix I J ℂ) :
    γ.frobeniusNorm^2 = (γᴴ * γ).trace.re := by
  rw [frobeniusNorm_sq, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

theorem state_factor_norm (h : ρ ∈ states I) {γ : Matrix I J ℂ} (eq : ρ = γ * γᴴ) :
    γ.frobeniusNorm = 1 := by
  have sq := hs_norm_sq γ
  rw [trace_mul_comm, ← eq, h.2, Complex.one_re] at sq
  nlinarith [frobeniusNorm_nonneg γ]

theorem state_factor_trace {γ : Matrix I J ℂ} (eq : ρ = γ * γᴴ) (A : Matrix I I ℂ) :
    (ρ * A).trace = (γᴴ * (A * γ)).trace := by
  rw [eq, ← Matrix.mul_assoc, trace_mul_cycle (γᴴ) A γ]

end BabaiDiameter
