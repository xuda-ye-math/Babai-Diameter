import BabaiDiameter.LogLog.QuantumOmegaNorm

/-! Orthogonal labels average the squared error of the normalized
matrix vectors. Passing to outer products costs at most a factor of two. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem coherent_vec (X : κ → Matrix ι ι ℂ) (v : ι × ι → ℂ) (a : κ) (i j : ι) :
    (coherent X *ᵥ v) ((a,i),j) = (Real.sqrt (Fintype.card κ):ℂ)⁻¹ *
      (sharp (X a) *ᵥ v) (i,j) := by
  simp only [coherent,mulVec_apply,dotProduct,row_apply,of_apply,Finset.mul_sum,mul_assoc]

theorem coherent_vec_sq (X Y : κ → Matrix ι ι ℂ) (v : ι × ι → ℂ) :
    l2Norm (coherent X *ᵥ v - coherent Y *ᵥ v) ^ 2 =
      (Fintype.card κ:ℝ)⁻¹ * ∑ a, l2Norm (sharp (X a) *ᵥ v - sharp (Y a) *ᵥ v)^2 := by
  rw [l2Norm_sq,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [l2Norm_sq,Fintype.sum_prod_type,Pi.sub_apply,coherent_vec,← mul_sub,norm_mul,
    norm_inv,Complex.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _),Finset.mul_sum]

variable [DecidableEq ι] [Nonempty ι] {V : Matrix ι ι ℂ} {h : ℝ}

theorem ket_norm_le (V : Matrix ι ι ℂ) : l2Norm (ket V) ≤ V.opNorm := by
  apply le_of_sq_le_sq _ (opNorm_nonneg _)
  rw [l2Norm_sq_eq_re,RCLike.re_to_complex,dotProduct_comm,← trace_vecMulVec]
  exact pure_trace_le V

omit [DecidableEq ι] [Nonempty ι] in
theorem coherent_vec_le [Nonempty κ] {X Y : κ → Matrix ι ι ℂ} {v : ι × ι → ℂ}
    (close : ∀ a, l2Norm (sharp (X a) *ᵥ v - sharp (Y a) *ᵥ v) ≤ h) :
    l2Norm (coherent X *ᵥ v - coherent Y *ᵥ v) ≤ h := by
  have hp := (l2Norm_nonneg _).trans (close (Classical.arbitrary κ))
  apply le_of_sq_le_sq _ hp
  rw [coherent_vec_sq,inv_mul_le_iff₀ (by positivity)]
  apply (Finset.sum_le_sum fun a _ =>
    (sq_le_sq₀ (l2Norm_nonneg _) hp).mpr (close a)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

variable [DecidableEq κ] [Nonempty κ] {X Y : κ → Matrix ι ι ℂ}
  (ux : ∀ a, X a ∈ unitaryGroup ι ℂ) (uy : ∀ a, Y a ∈ unitaryGroup ι ℂ)
include ux uy

theorem coherent_pure_close (hv : V ∈ unitaryGroup ι ℂ)
    (close : ∀ a, (X a * V * (X a)ᴴ - Y a * V * (Y a)ᴴ).opNorm ≤ h) :
    (coherent X * pure V * (coherent X)ᴴ -
      coherent Y * pure V * (coherent Y)ᴴ).traceNorm ≤ 2*h := by
  have b (a : κ) : l2Norm (sharp (X a) *ᵥ ket V - sharp (Y a) *ᵥ ket V) ≤ h := by
    rw [sharp_ket,sharp_ket,← ket_sub]
    exact (ket_norm_le _).trans (close a)
  have t := (ket_norm_le V).trans (opNorm_le_one_of_unitary hv)
  rw [pure,outer_conj,outer_conj,mul_comm (2:ℝ)]
  apply (traceNorm_vecMulVec_sub_le _ _).trans
  refine mul_le_mul (coherent_vec_le b) ?_ (l2Norm_nonneg _) ((l2Norm_nonneg _).trans
    (coherent_vec_le b))
  apply (l2Norm_add_le _ _).trans
  rw [l2Norm_isometry_mulVec (coherent_isometry ux),l2Norm_isometry_mulVec (coherent_isometry uy)]
  linarith

theorem omega_letters_close {τ : Law (Matrix ι ι ℂ)}
    (supp : ∀ U ∈ τ.support, U ∈ unitaryGroup ι ℂ)
    (close : ∀ a, ∀ V ∈ τ.support, (X a * V * (X a)ᴴ - Y a * V * (Y a)ᴴ).opNorm ≤ h) :
    (omegaState X (choi τ) - omegaState Y (choi τ)).traceNorm ≤ 2*h := by
  rw [omegaState,omegaState,choi_eq,← mean_conj,← mean_conj]
  apply (left_distance _ _).trans
  exact mean_distance τ fun V v => coherent_pure_close ux uy (supp V v) (fun a => close a V v)

end BabaiDiameter.LogLog.Quantum
