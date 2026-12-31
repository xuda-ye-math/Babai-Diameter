import BabaiDiameter.LogLog.QuantumEnsembleLaw

/-! Normalized matrix coefficients and changes of pure states. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι G : Type*} [Fintype ι] {μ ν : Law G} {A : G → Matrix ι ι ℂ} {ε γ : ℝ}

theorem mean_trace (μ : Law G) (A : G → Matrix ι ι ℂ) (L : Matrix ι ι ℂ) :
    (mean μ A * L).trace.re = μ.ex (fun g => (A g * L).trace.re) := by
  simp only [mean,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,Complex.re_sum,
    Complex.smul_re,smul_eq_mul,Law.ex_eq_sum_support]

theorem mean_coeff_norm (μ : Law G) (A : G → Matrix ι ι ℂ) (L : Matrix ι ι ℂ) :
    ‖(mean μ A * L).trace‖ ≤ μ.ex (fun g => ‖(A g * L).trace‖) := by
  simp only [mean,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,Law.ex_eq_sum_support]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun g _ => by rw [norm_smul,Real.norm_of_nonneg (μ.mass_nonneg g)]

theorem trace_bound (M : Matrix ι ι ℂ) :
    ‖M.trace‖ ≤ (Fintype.card ι:ℝ) * M.opNorm := by
  rw [trace]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum fun i _ => norm_apply_le_opNorm M i i).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

variable [DecidableEq ι]

theorem mean_statDist [Fintype G] (h : ∀ g, State (A g)) (dist : statDist μ ν ≤ ε) :
    (mean μ A - mean ν A).traceNorm ≤ 2*ε := by
  rw [mean_avg,mean_avg]
  simp only [avg,← Finset.sum_sub_distrib,← sub_smul]
  apply (traceNorm_sum_le _ _).trans
  simp only [traceNorm_real_smul,fun g => (h g).traceNorm_eq,mul_one]
  rw [statDist_eq_half_sum] at dist
  linarith

theorem pure_conjugate (X U : Matrix ι ι ℂ) :
    sharp X * pure U * (sharp X)ᴴ = pure (X * U * Xᴴ) := by
  rw [pure,outer_conj,sharp_ket,pure]

theorem pure_sharp_trace (U X : Matrix ι ι ℂ) :
    (pure U * sharp X).trace =
      (Fintype.card ι:ℂ)⁻¹ * (Uᴴ * (X * U * Xᴴ)).trace := by
  rw [trace_mul_comm,pure,mul_vecMulVec,trace_vecMulVec,sharp_ket,dotProduct,Fintype.sum_prod_type,
    trace_mul_comm,trace]
  simp only [diag_apply,Matrix.mul_apply (M:=X*U*Xᴴ),conjTranspose_apply,Pi.star_apply,
    ket,star_mul',star_inv₀,Complex.star_def,Complex.conj_ofReal,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [mul_mul_mul_comm,← mul_inv,sqrt_card]

variable [Nonempty ι] {X U V : Matrix ι ι ℂ}

theorem pure_distance (hu : U ∈ unitaryGroup ι ℂ) (hv : V ∈ unitaryGroup ι ℂ) :
    (pure U - pure V).traceNorm ≤ 2 * (U - V).opNorm := by
  apply (traceNorm_vecMulVec_sub_le (ket U) (ket V)).trans
  rw [← ket_sub,mul_comm (2:ℝ)]
  refine mul_le_mul (ket_norm_le _) ?_ (l2Norm_nonneg _) (opNorm_nonneg _)
  apply (l2Norm_add_le _ _).trans
  linarith only [ket_norm_le U,ket_norm_le V,opNorm_le_one_of_unitary hu,opNorm_le_one_of_unitary hv]

theorem pure_kernel (hx : X ∈ unitaryGroup ι ℂ) (U : Matrix ι ι ℂ)
    (small : (X * U * Xᴴ - U).opNorm ≤ ε) :
    (pure U * (sharp X - 1)ᴴ * (sharp X - 1)).trace.re ≤ ε^2 := by
  have e : X * Xᴴ = 1 := mem_unitaryGroup_iff.mp hx
  rw [trace_mul_cycle,pure_commutator hx,Matrix.sub_mul,Matrix.mul_assoc U,e,Matrix.mul_one]
  exact (pure_trace_le _).trans
    ((sq_le_sq₀ (opNorm_nonneg _) ((opNorm_nonneg _).trans small)).mpr small)

theorem pure_gap {T : Matrix ι ι ℂ}
    (close : (T - Uᴴ * (X * U * Xᴴ)).opNorm ≤ ε)
    (small : ‖T.trace‖ ≤ (1 - γ) * Fintype.card ι) :
    ‖(pure U * sharp X).trace‖ ≤ 1 - γ + ε := by
  let Y := Uᴴ * (X * U * Xᴴ)
  have b : ‖(T-Y).trace‖ ≤ (Fintype.card ι:ℝ) * ε := (trace_bound _).trans
    (mul_le_mul_of_nonneg_left close (by positivity))
  rw [trace_sub] at b
  rw [pure_sharp_trace,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity)]
  change ‖Y.trace‖ ≤ _
  linarith only [small,b,norm_sub_norm_le T.trace Y.trace,norm_sub_norm_le Y.trace T.trace,
    norm_sub_rev T.trace Y.trace]

end BabaiDiameter.LogLog.Quantum
