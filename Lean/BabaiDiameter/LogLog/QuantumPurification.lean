import BabaiDiameter.LogLog.QuantumCoherent

/-! A factor M with density M Mᴴ may be regarded as the coefficient array
of a pure state with a third register F. Swapping the first and third
registers exposes the complementary reduced state. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {α ι F : Type*} {M : Matrix (α × ι) F ℂ}

def reshuffle (M : Matrix (α × ι) F ℂ) : Matrix (F × ι) α ℂ :=
  Matrix.of fun r a => M (a,r.2) r.1

theorem reshuffle_sub (M N : Matrix (α × ι) F ℂ) :
    reshuffle (M - N) = reshuffle M - reshuffle N := rfl

variable [Fintype ι] [Fintype F]

theorem reshuffle_left (M : Matrix (α × ι) F ℂ) :
    leftMarginal (M * Mᴴ) = ((reshuffle M)ᴴ * reshuffle M)ᵀ := by
  ext i j
  simp only [leftMarginal,reshuffle,Matrix.mul_apply,of_apply,transpose_apply,conjTranspose_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable [Fintype α]

omit [Fintype ι] in
theorem reshuffle_right (M : Matrix (α × ι) F ℂ) :
    rightMarginal (reshuffle M * (reshuffle M)ᴴ) = rightMarginal (M * Mᴴ) := by
  ext i j
  simp only [rightMarginal,reshuffle,Matrix.mul_apply,of_apply,conjTranspose_apply]
  rw [Finset.sum_comm]

theorem reshuffle_trace (M : Matrix (α × ι) F ℂ) :
    trace (reshuffle M * (reshuffle M)ᴴ) = trace (M * Mᴴ) := by
  rw [trace_mul_comm,← trace_transpose,← reshuffle_left]
  rw [trace,trace,Fintype.sum_prod_type]
  rfl

theorem reshuffle_state (h : State (M * Mᴴ)) :
    State (reshuffle M * (reshuffle M)ᴴ) :=
  ⟨posSemidef_self_mul_conjTranspose _, (reshuffle_trace M).trans h.2⟩

theorem left_factor_state (h : State (M * Mᴴ)) : State (leftMarginal (M * Mᴴ)) := by
  refine ⟨?_,?_⟩
  · rw [reshuffle_left]
    exact (posSemidef_conjTranspose_mul_self _).transpose
  · have ht := h.2
    rw [trace,Fintype.sum_prod_type] at ht
    exact ht

variable [DecidableEq α] [DecidableEq ι] [DecidableEq F]

theorem reshuffle_entropy (M : Matrix (α × ι) F ℂ) :
    entropy (leftMarginal (M * Mᴴ)) = entropy (reshuffle M * (reshuffle M)ᴴ) := by
  let V := reshuffle M
  have h := entropy_eq_sum (isDiagonalization_singularValues_sq Vᴴ)
  rw [conjTranspose_conjTranspose] at h
  rw [reshuffle_left,entropy_eq_sum (isDiagonalization_singularValues_sq V).transpose,h]
  exact (sum_singularValues_conjTranspose V (fun t => negMulLog (t^2)) (by simp)).symm

theorem reshuffle_le {c : ℝ} (hc : 0 ≤ c)
    (h : reshuffle M * (reshuffle M)ᴴ ≤ c • 1) : leftMarginal (M * Mᴴ) ≤ c • 1 := by
  have ht := Matrix.mul_conjTranspose_le_smul_one (X := (reshuffle M)ᴴ) hc
    (by rw [conjTranspose_conjTranspose]; exact h)
  rw [conjTranspose_conjTranspose,Matrix.le_iff] at ht
  have p := ht.transpose
  rw [transpose_sub,transpose_smul,transpose_one] at p
  rw [reshuffle_left,Matrix.le_iff]
  exact p

omit [DecidableEq α] [DecidableEq ι] in
theorem reshuffle_tensor (P : Matrix α α ℂ) (Q : Matrix ι ι ℂ) (M : Matrix (α × ι) F ℂ) :
    reshuffle ((P ⊗ₖ Q) * M) = ((1:Matrix F F ℂ) ⊗ₖ Q) * reshuffle M * Pᵀ := by
  ext ⟨f,b⟩ a
  simp only [reshuffle,of_apply,Matrix.mul_apply,Fintype.sum_prod_type,transpose_apply,
    kronecker_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul,← Finset.ite_sum_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq α] in
theorem reshuffle_sharp (M : Matrix (ι × ι) F ℂ) {U : Matrix ι ι ℂ}
    (hu : U ∈ unitaryGroup ι ℂ) :
    reshuffle (sharp U * M) * (reshuffle (sharp U * M))ᴴ =
      ((1:Matrix F F ℂ) ⊗ₖ Uᴴᵀ) * (reshuffle M * (reshuffle M)ᴴ) *
        ((1:Matrix F F ℂ) ⊗ₖ Uᴴᵀ)ᴴ := by
  have u : Uᵀ * Uᵀᴴ = 1 := mem_unitaryGroup_iff.mp (transpose_mem_unitaryGroup_iff.mpr hu)
  rw [sharp,reshuffle_tensor,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᵀ,u,
    Matrix.mul_one,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end BabaiDiameter.LogLog.Quantum
