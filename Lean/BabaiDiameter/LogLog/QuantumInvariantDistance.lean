import BabaiDiameter.LogLog.QuantumInvariantBounds

/-! Distances of states, coefficients and weighted displacements. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Stationary

variable {d T δ : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E σ U : Matrix ι ι ℂ}

theorem root_norm (st : State σ) : σ.sqrt.frobeniusNorm = 1 := by
  nlinarith only [Plateau.norm_sq st,frobeniusNorm_nonneg σ.sqrt]

theorem distance (st : State σ) (hu : U ∈ unitaryGroup ι ℂ) :
    (U*σ*Uᴴ-σ).traceNorm ≤ 2*(CFC.sqrt σ*U-U*CFC.sqrt σ).frobeniusNorm := by
  have h : U*Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  have h' : Uᴴ*U = 1 := mem_unitaryGroup_iff'.mp hu
  let D := U*σ.sqrt-σ.sqrt*U
  have eq : U*σ-σ*U = D*σ.sqrt+σ.sqrt*D := by
    unfold D
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc U σ.sqrt,
      Matrix.mul_assoc σ.sqrt U,← Matrix.mul_assoc σ.sqrt σ.sqrt,st.1.sqrt_mul_self]
    abel
  rw [← traceNorm_mul_coisometry _ h,Matrix.sub_mul,Matrix.mul_assoc _ Uᴴ,h',Matrix.mul_one,eq]
  apply (traceNorm_add_le _ _).trans
  apply (add_le_add (traceNorm_mul_le_frobeniusNorm _ _)
    (traceNorm_mul_le_frobeniusNorm _ _)).trans
  rw [root_norm st,mul_one,one_mul,two_mul]
  unfold D
  rw [frobeniusNorm_sub_comm]
  exact le_rfl

theorem weighted_sq (st : State σ) (X : Matrix ι ι ℂ) :
    (X*CFC.sqrt σ).frobeniusNorm^2 = (trace (σ*(Xᴴ*X))).re := by
  change (X*σ.sqrt).frobeniusNorm^2 = _
  rw [frobeniusNorm_sq_eq_re_trace,RCLike.re_to_complex,conjTranspose_mul,conjTranspose_sqrt,
    ← Matrix.mul_assoc,Matrix.mul_assoc σ.sqrt Xᴴ,trace_mul_cycle,st.1.sqrt_mul_self]

theorem coeff (st : State σ) (hu : U ∈ unitaryGroup ι ℂ) : ‖trace (σ*U)‖ ≤ 1 := by
  have h : U*Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  exact (norm_trace_le_traceNorm _).trans_eq
    ((traceNorm_mul_coisometry _ h).trans st.traceNorm_eq)

theorem move_sq (st : State σ) (hu : U ∈ unitaryGroup ι ℂ) :
    ((U-1)*CFC.sqrt σ).frobeniusNorm^2 = 2-2*(trace (σ*U)).re := by
  have h : Uᴴ*U = 1 := mem_unitaryGroup_iff'.mp hu
  have conj : (trace (σ*Uᴴ)).re = (trace (σ*U)).re := by
    rw [trace_mul_comm,← st.1.isHermitian.eq,← conjTranspose_mul,
      trace_conjTranspose,Complex.star_def,Complex.conj_re,st.1.isHermitian.eq]
  rw [weighted_sq st,conjTranspose_sub,conjTranspose_one,Matrix.sub_mul,Matrix.mul_sub Uᴴ,
    h,Matrix.mul_one,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_sub,
    Matrix.mul_one,trace_sub,trace_sub,trace_sub,Complex.sub_re,Complex.sub_re,Complex.sub_re,
    conj,st.re]
  ring

theorem conclude (st : State σ) (hu : U ∈ unitaryGroup ι ℂ) (big : 10^30 ≤ T)
    (gap : 1/T ≤ δ)
    (co : ‖trace (σ*U)‖ ≤ 1-δ^2/8+4/T^100) :
    δ/3 ≤ ((U-1)*CFC.sqrt σ).frobeniusNorm := by
  apply le_of_sq_le_sq _ (frobeniusNorm_nonneg _)
  rw [move_sq st hu]
  apply (displacement big gap).trans
  rw [show 8/T^100 = 2*(4/T^100) by ring]
  linarith only [(Complex.re_le_norm _).trans co]

end Stationary
end BabaiDiameter.LogLog.Quantum
