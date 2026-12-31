import BabaiDiameter.LogLog.QuantumOmega

/-! Almost commuting unitaries perturb the purification in Frobenius norm.
Passing to its reduced density matrix costs a factor of two. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι F : Type*} [Fintype ι] [Fintype F]

theorem gram_frobenius (M : Matrix ι F ℂ) :
    M.frobeniusNorm ^ 2 = (trace (M * Mᴴ)).re := by
  rw [frobeniusNorm_sq_eq_re_trace,trace_mul_comm,RCLike.re_to_complex]

theorem gram_norm {M : Matrix ι F ℂ} (h : State (M * Mᴴ)) : M.frobeniusNorm = 1 := by
  have ht := gram_frobenius M
  rw [h.2,Complex.one_re] at ht
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg M),ht,Real.sqrt_one]

theorem reshuffle_norm (M : Matrix (ι × ι) F ℂ) :
    (reshuffle M).frobeniusNorm = M.frobeniusNorm := by
  have ht := gram_frobenius (reshuffle M)
  rw [reshuffle_trace,← gram_frobenius] at ht
  exact (sq_eq_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp ht

theorem gram_distance [DecidableEq ι] {M N : Matrix ι F ℂ} (hm : State (M * Mᴴ))
    (hn : State (N * Nᴴ)) :
    (M * Mᴴ - N * Nᴴ).traceNorm ≤ 2 * (M - N).frobeniusNorm := by
  apply (traceNorm_sub_le_add_sub _ (N * Mᴴ) _).trans
  rw [← Matrix.sub_mul,← Matrix.mul_sub,← conjTranspose_sub]
  refine (add_le_add (traceNorm_mul_le_frobeniusNorm _ _)
    (traceNorm_mul_le_frobeniusNorm _ _)).trans_eq ?_
  rw [frobeniusNorm_conjTranspose,frobeniusNorm_conjTranspose,gram_norm hm,gram_norm hn,
    mul_one,one_mul,two_mul]

theorem pure_trace (V : Matrix ι ι ℂ) :
    trace (pure V) = (Fintype.card ι:ℂ)⁻¹ * trace (V * Vᴴ) := by
  rw [trace,Fintype.sum_prod_type,trace]
  simp only [diag_apply,pure_apply,Matrix.mul_apply,conjTranspose_apply,Finset.mul_sum]

variable [DecidableEq ι] {U : Matrix ι ι ℂ} {τ : Law (Matrix ι ι ℂ)} {δ : ℝ}

theorem pure_trace_le [Nonempty ι] (V : Matrix ι ι ℂ) :
    (trace (pure V)).re ≤ V.opNorm ^ 2 := by
  have h := frobeniusNorm_mul_le_opNorm_mul V (1:Matrix ι ι ℂ)
  rw [Matrix.mul_one,frobeniusNorm_one] at h
  have s := (sq_le_sq₀ (frobeniusNorm_nonneg _) (le_trans (frobeniusNorm_nonneg _) h)).mpr h
  rw [mul_pow,Real.sq_sqrt (by positivity)] at s
  rw [pure_trace,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.re_ofReal_mul,
    ← gram_frobenius,inv_mul_le_iff₀ (by positivity),mul_comm (Fintype.card ι:ℝ)]
  exact s

omit [DecidableEq ι] in
theorem ket_sub (V W : Matrix ι ι ℂ) : ket (V - W) = ket V - ket W := by
  funext i
  simp only [ket,Matrix.sub_apply,mul_sub,Pi.sub_apply]

theorem pure_commutator (hu : U ∈ unitaryGroup ι ℂ) (V : Matrix ι ι ℂ) :
    (sharp U - 1) * pure V * (sharp U - 1)ᴴ = pure ((U * V - V * U) * Uᴴ) := by
  have e : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  rw [pure,outer_conj,Matrix.sub_mulVec,one_mulVec,sharp_ket,Matrix.sub_mul,Matrix.mul_assoc V,
    e,Matrix.mul_one,pure,ket_sub]

theorem sharp_norm [Nonempty ι] (hu : U ∈ unitaryGroup ι ℂ)
    (close : ∀ V ∈ τ.support, 2 * (U * V - V * U).opNorm ≤ δ) (d : 0 ≤ δ)
    (M : Matrix (ι × ι) F ℂ) (em : choi τ = M * Mᴴ) :
    (sharp U * M - M).frobeniusNorm ≤ δ / 2 := by
  let T := sharp U - 1
  have eq : sharp U * M - M = T * M := by rw [show T = _ from rfl,Matrix.sub_mul,Matrix.one_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [eq,gram_frobenius,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc T,← em,
    choi_eq,← mean_conj]
  have b : ∀ V ∈ τ.support, (trace (T * pure V * Tᴴ)).re ≤ (δ / 2)^2 := by
    intro V hv
    rw [show T = sharp U - 1 from rfl,pure_commutator hu]
    apply (pure_trace_le _).trans
    apply (sq_le_sq₀ (opNorm_nonneg _) (by positivity)).mpr
    exact (opNorm_mul_le_left _ (by rw [opNorm_conjTranspose]; exact opNorm_le_one_of_unitary hu)).trans
      (by linarith [close V hv])
  have h := τ.ex_le_const_support b
  simpa only [mean,trace_sum,trace_smul,Complex.re_sum,Complex.smul_re,
    smul_eq_mul,Law.ex_eq_sum_support] using h

theorem prefix_distance [DecidableEq F] [Nonempty ι] (hu : U ∈ unitaryGroup ι ℂ)
    (supp : ∀ V ∈ τ.support, V ∈ unitaryGroup ι ℂ)
    (close : ∀ V ∈ τ.support, 2 * (U * V - V * U).opNorm ≤ δ) (d : 0 ≤ δ)
    (M : Matrix (ι × ι) F ℂ) (em : choi τ = M * Mᴴ) :
    (((1:Matrix F F ℂ) ⊗ₖ Uᴴᵀ) * (reshuffle M * (reshuffle M)ᴴ) *
      ((1:Matrix F F ℂ) ⊗ₖ Uᴴᵀ)ᴴ - reshuffle M * (reshuffle M)ᴴ).traceNorm ≤ δ := by
  have h := choi_state supp
  rw [em] at h
  have t := State.conj h (sharp_unitary hu)
  rw [← Matrix.mul_assoc,Matrix.mul_assoc _ Mᴴ,← conjTranspose_mul] at t
  rw [← reshuffle_sharp M hu]
  apply (gram_distance (reshuffle_state t) (reshuffle_state h)).trans
  rw [← reshuffle_sub,reshuffle_norm]
  linarith [sharp_norm hu close d M em]

end BabaiDiameter.LogLog.Quantum
