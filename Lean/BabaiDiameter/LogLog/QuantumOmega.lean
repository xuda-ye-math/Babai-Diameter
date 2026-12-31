import BabaiDiameter.LogLog.QuantumPurification

/-! The coherent state has a maximally mixed second marginal. Its
complement is an average of conjugates with norm at most 1/d. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ F : Type*} [Fintype ι] [DecidableEq ι] [Fintype F]
  {M : Matrix (ι × ι) F ℂ} {X : κ → Matrix ι ι ℂ}
  {τ : Law (Matrix ι ι ℂ)}

theorem card_smul (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (Fintype.card ι:ℂ)⁻¹ • (1:Matrix ι ι ℂ) = (Fintype.card ι:ℝ)⁻¹ • (1:Matrix ι ι ℂ) := by
  ext i j
  rw [Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_inv,
    Complex.ofReal_natCast]

theorem flat_entropy (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    entropy ((Fintype.card ι:ℂ)⁻¹ • (1:Matrix ι ι ℂ)) = log (Fintype.card ι) := by
  have pos : (0:ℝ) < Fintype.card ι := by positivity
  rw [card_smul,entropy_eq_sum ((isDiagonalization_one
    (unitaryGroup ι ℂ).one_mem).smul (Fintype.card ι:ℝ)⁻¹)]
  simp only [mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,negMulLog_def,log_inv]
  field_simp

omit [DecidableEq ι] in
theorem factor_exists {A : Matrix ι ι ℂ} (h : A.PosSemidef) :
    ∃ M : Matrix ι ι ℂ, A = M * Mᴴ := by
  obtain ⟨Y,e⟩ := h.exists_eq_conjTranspose_mul_self
  exact ⟨Yᴴ,by rw [conjTranspose_conjTranspose,e]⟩

theorem reshuffle_flat
    (flat : leftMarginal (M * Mᴴ) = (Fintype.card ι:ℂ)⁻¹ • (1:Matrix ι ι ℂ)) :
    (reshuffle M)ᴴ * reshuffle M = (Fintype.card ι:ℝ)⁻¹ • (1:Matrix ι ι ℂ) := by
  rw [reshuffle_left,card_smul] at flat
  rw [← transpose_transpose ((reshuffle M)ᴴ * reshuffle M),flat,transpose_smul,transpose_one]

theorem sharp_flat [DecidableEq F] {U : Matrix ι ι ℂ} (hu : U ∈ unitaryGroup ι ℂ)
    (flat : leftMarginal (M * Mᴴ) = (Fintype.card ι:ℂ)⁻¹ • (1:Matrix ι ι ℂ)) :
    leftMarginal ((sharp U * M) * (sharp U * M)ᴴ) =
      (Fintype.card ι:ℂ)⁻¹ • (1:Matrix ι ι ℂ) := by
  let P := (1:Matrix F F ℂ) ⊗ₖ Uᴴᵀ
  have hp : Pᴴ * P = 1 := mem_unitaryGroup_iff'.mp
    (kron_unitary (unitaryGroup F ℂ).one_mem
      (transpose_mem_unitaryGroup_iff.mpr (Unitary.star_mem hu)))
  have ht : Uᵀᴴ * Uᵀ = 1 := mem_unitaryGroup_iff'.mp (transpose_mem_unitaryGroup_iff.mpr hu)
  rw [reshuffle_left,sharp,reshuffle_tensor,conjTranspose_mul,conjTranspose_mul]
  change (Uᵀᴴ * ((reshuffle M)ᴴ * Pᴴ) * (P * reshuffle M * Uᵀ))ᵀ = _
  rw [Matrix.mul_assoc,← Matrix.mul_assoc _ (P * reshuffle M),Matrix.mul_assoc _ Pᴴ,
    ← Matrix.mul_assoc Pᴴ,hp,Matrix.one_mul,reshuffle_flat flat,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,ht,transpose_smul,transpose_one,card_smul]

variable [Fintype κ]

omit [DecidableEq ι] in
theorem omega_factor (X : κ → Matrix ι ι ℂ) (M : Matrix (ι × ι) F ℂ) :
    omegaState X (M * Mᴴ) = leftMarginal ((coherent X * M) * (coherent X * M)ᴴ) := by
  rw [omegaState,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem gram_apply {m n : Type*} [Fintype n] (P : Matrix m n ℂ) (i j : m) :
    (P * Pᴴ) i j = ∑ a, P i a * star (P j a) := by
  simp only [Matrix.mul_apply,conjTranspose_apply]

omit [DecidableEq ι] [Fintype F] in
theorem reshuffle_coherent (X : κ → Matrix ι ι ℂ) (M : Matrix (ι × ι) F ℂ) :
    reshuffle (coherent X * M) * (reshuffle (coherent X * M))ᴴ =
      ∑ a, (Fintype.card κ:ℝ)⁻¹ •
        (reshuffle (sharp (X a) * M) * (reshuffle (sharp (X a) * M))ᴴ) := by
  ext ⟨f,b⟩ ⟨g,c⟩
  simp only [gram_apply,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_natCast,Fintype.sum_prod_type,reshuffle,
    of_apply,coherent_block,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [mul_comm,card_scale,mul_comm (star _)]

omit [DecidableEq ι] in
theorem omega_right_blocks (X : κ → Matrix ι ι ℂ) (M : Matrix (ι × ι) F ℂ) :
    rightMarginal (omegaState X (M * Mᴴ)) =
      ∑ a, (Fintype.card κ:ℝ)⁻¹ • leftMarginal ((sharp (X a) * M) * (sharp (X a) * M)ᴴ) := by
  rw [omega_factor]
  ext i j
  simp only [rightMarginal,leftMarginal,of_apply,gram_apply,Matrix.sum_apply,
    Matrix.smul_apply,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,
    coherent_block,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by rw [mul_comm,card_scale,mul_comm (star _)]

theorem uniform_scale (κ : Type*) [Fintype κ] [Nonempty κ]
    {E : Type*} [AddCommMonoid E] [Module ℝ E] (y : E) :
    (∑ _a : κ, (Fintype.card κ:ℝ)⁻¹ • y) = y := by
  rw [← Finset.sum_smul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_inv_cancel₀ (by positivity),one_smul]

variable [Nonempty κ]
  (unit : ∀ a, X a ∈ unitaryGroup ι ℂ)
  (supp : ∀ U ∈ τ.support, U ∈ unitaryGroup ι ℂ)

include unit in
theorem coherent_state {ρ : Matrix (ι × ι) (ι × ι) ℂ} (h : State ρ) :
    State (coherent X * ρ * (coherent X)ᴴ) := by
  refine ⟨h.1.mul_mul_conjTranspose_same _,?_⟩
  rw [trace_mul_cycle,coherent_isometry unit,Matrix.one_mul,h.2]

include unit in
theorem omega_state_of_state {ρ : Matrix (ι × ι) (ι × ι) ℂ} (h : State ρ) :
    State (omegaState X ρ) := by
  obtain ⟨M,e⟩ := factor_exists h.1
  have hc := coherent_state unit h
  rw [e,omega_factor]
  rw [e,← Matrix.mul_assoc,Matrix.mul_assoc _ Mᴴ,← conjTranspose_mul] at hc
  exact left_factor_state hc

include unit supp

theorem omega_state [Nonempty ι] : State (omegaState X (choi τ)) :=
  omega_state_of_state unit (choi_state supp)

theorem omega_right [Nonempty ι] :
    rightMarginal (omegaState X (choi τ)) = (Fintype.card ι:ℂ)⁻¹ • (1:Matrix ι ι ℂ) := by
  obtain ⟨M,e⟩ := factor_exists (choi_state supp).1
  have flat := choi_leftMarginal supp
  rw [e] at flat
  rw [e,omega_right_blocks]
  simp only [fun a => sharp_flat (unit a) flat,uniform_scale]

theorem omega_le [Nonempty ι] [DecidableEq κ] :
    omegaState X (choi τ) ≤ (Fintype.card ι:ℝ)⁻¹ • (1:Matrix (κ × ι) (κ × ι) ℂ) := by
  obtain ⟨M,e⟩ := factor_exists (choi_state supp).1
  have flat := choi_leftMarginal supp
  rw [e] at flat
  rw [e,omega_factor]
  apply reshuffle_le (by positivity)
  rw [reshuffle_coherent]
  refine le_trans ?_ (uniform_scale κ _).le
  refine Finset.sum_le_sum fun a _ => ?_
  apply smul_le_smul_of_nonneg_left _ (by positivity)
  exact Matrix.mul_conjTranspose_le_smul_one (by positivity)
    (reshuffle_flat (sharp_flat (unit a) flat)).le

end BabaiDiameter.LogLog.Quantum
