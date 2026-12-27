import BabaiDiameter.Diagonal.Basis

/-! The spectral theorem for a complex unitary matrix via two commuting Hermitian parts. -/
set_option autoImplicit false
namespace BabaiDiameter.Diagonal
open Matrix
open scoped ComplexConjugate
variable {I J K α : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {a b D τ ε : ℝ}

theorem diag_unit {d : I → ℂ} :
    diagonal d ∈ unitaryGroup I ℂ ↔ ∀ i, ‖d i‖ = 1 := by
  rw [mem_unitaryGroup_iff',star_eq_conjTranspose,diagonal_conjTranspose,
    diagonal_mul_diagonal,← diagonal_one,diagonal_eq_diagonal_iff]
  apply forall_congr'
  intro i
  change star (d i) * d i = 1 ↔ _
  rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  norm_cast
  constructor
  · intro p
    nlinarith [norm_nonneg (d i)]
  · intro p
    rw [p,one_pow]

theorem parts {A : Matrix I I ℂ} (u : A ∈ unitaryGroup I ℂ) :
    ∃ V ∈ unitaryGroup I ℂ, ∀ i j, i ≠ j → coord V A i j = 0 := by
  let f : Bool → Matrix I I ℂ := fun t =>
    if t then A + Aᴴ else Complex.I • (A - Aᴴ)
  have herm : ∀ t, (f t).IsHermitian := by
    intro t
    cases t
    · change (Complex.I • (A-Aᴴ))ᴴ = _
      rw [conjTranspose_smul,Complex.star_def,Complex.conj_I,conjTranspose_sub,
        conjTranspose_conjTranspose,neg_smul,← smul_neg,neg_sub]
      rfl
    · change (A+Aᴴ)ᴴ = A+Aᴴ
      rw [conjTranspose_add,conjTranspose_conjTranspose,add_comm]
  have pair : f true*f false = f false*f true := by
    have a : A * Aᴴ = 1 := u.2
    have b : Aᴴ * A = 1 := u.1
    change (A+Aᴴ)*(Complex.I • (A-Aᴴ)) = (Complex.I • (A-Aᴴ))*(A+Aᴴ)
    rw [Matrix.mul_smul,Matrix.smul_mul]
    congr 1
    simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,a,b]
    abel
  obtain ⟨V,v,d,e⟩ := exists_simultaneous_diagonalization herm
    (by intro r s; cases r <;> cases s; exact rfl; exact pair.symm; exact pair; exact rfl)
  refine ⟨V,v,?_⟩
  intro i j ne
  have off (t : Bool) : coord V (f t) i j = 0 := by
    rw [coord,(e t).conj_eq,diagonal_apply_ne _ ne]
  have p := off true
  have q := off false
  simp only [f,ite_true,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,coord] at p
  simp only [f,Bool.false_eq_true,ite_false,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,coord] at q
  have z := (mul_eq_zero.mp q).resolve_left Complex.I_ne_zero
  unfold coord
  linear_combination (p+z)/2

theorem spectral {A : Matrix I I ℂ} (u : A ∈ unitaryGroup I ℂ) :
    ∃ V ∈ unitaryGroup I ℂ, ∃ d : I → ℂ, (∀ i, ‖d i‖ = 1) ∧ coord V A = diagonal d := by
  obtain ⟨V,v,h⟩ := parts u
  let d := fun i => coord V A i i
  have eq : coord V A = diagonal d := by
    ext i j
    by_cases he : i = j
    · subst j; rw [diagonal_apply_eq]
    · rw [diagonal_apply_ne _ he,h i j he]
  exact ⟨V,v,d,diag_unit.mp (eq ▸ coord_unit v u),eq⟩

end BabaiDiameter.Diagonal
