import BabaiDiameter.LogLog.QuantumCompress

/-! Conjugating the letters moves a single conjugation to the compressed
observable and a single conjugation to its argument. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type*}

theorem sharp_adjoint (U : Matrix ι ι ℂ) : sharp Uᴴ = (sharp U)ᴴ := by
  rw [sharp,sharp,conjTranspose_kronecker,conjTranspose_conjTranspose,
    transpose_conjTranspose,← conjTranspose_transpose,conjTranspose_conjTranspose]

variable [Fintype ι]

theorem sharp_mul (U V : Matrix ι ι ℂ) : sharp (U * V) = sharp U * sharp V := by
  rw [sharp,sharp,sharp,conjTranspose_mul,transpose_mul,mul_kronecker_mul]

def R (X Y : κ → Matrix ι ι ℂ) (e a : κ) : Matrix (ι × ι) (ι × ι) ℂ :=
  sharp ((Y e)ᴴ * X a * Y e)

def W (X Y : κ → Matrix ι ι ℂ) (e b a : κ) : Matrix (ι × ι) (ι × ι) ℂ :=
  (R X Y e b)ᴴ * R X Y e a

variable [DecidableEq ι] {U : Matrix ι ι ℂ} {X Y : κ → Matrix ι ι ℂ}
  (ux : ∀ a, X a ∈ unitaryGroup ι ℂ)
  (uy : ∀ a, Y a ∈ unitaryGroup ι ℂ)

include ux in
theorem conjugated_unit (hu : U ∈ unitaryGroup ι ℂ) (a : κ) :
    Uᴴ * X a * U ∈ unitaryGroup ι ℂ :=
  (unitaryGroup ι ℂ).mul_mem ((unitaryGroup ι ℂ).mul_mem (Unitary.star_mem hu) (ux a)) hu

include ux uy in
theorem R_unit (e a : κ) : R X Y e a ∈ unitaryGroup (ι × ι) ℂ :=
  sharp_unitary (conjugated_unit ux (uy e) a)

include ux uy in
theorem W_unit (e b a : κ) : W X Y e b a ∈ unitaryGroup (ι × ι) ℂ :=
  (unitaryGroup _ ℂ).mul_mem (Unitary.star_mem (R_unit ux uy e b)) (R_unit ux uy e a)

include ux uy in
theorem W_diag (e a : κ) : W X Y e a a = 1 :=
  mem_unitaryGroup_iff'.mp (R_unit ux uy e a)

variable [Fintype κ] [DecidableEq κ]

theorem testBlock_conj (Q : Matrix (κ × ι) (κ × ι) ℂ) (hu : U ∈ unitaryGroup ι ℂ)
    (b a : κ) :
    testBlock (((1:Matrix κ κ ℂ) ⊗ₖ U) * Q * ((1:Matrix κ κ ℂ) ⊗ₖ U)ᴴ) b a =
      sharp U * testBlock Q b a * (sharp U)ᴴ := by
  have bar : Uᴴᵀ * Uᴴᵀᴴ = 1 := mem_unitaryGroup_iff.mp
    (transpose_mem_unitaryGroup_iff.mpr (Unitary.star_mem hu))
  rw [testBlock,testBlock,conjTranspose_kronecker,conjTranspose_one,block_kron_right,
    block_kron_left,sharp,conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,
    Matrix.mul_one,bar]

theorem compressed_conj (X : κ → Matrix ι ι ℂ) (Q : Matrix (κ × ι) (κ × ι) ℂ)
    (hu : U ∈ unitaryGroup ι ℂ) :
    compressed (fun a => Uᴴ * X a * U) Q =
      (sharp U)ᴴ * compressed X
        (((1:Matrix κ κ ℂ) ⊗ₖ U) * Q * ((1:Matrix κ κ ℂ) ⊗ₖ U)ᴴ) * sharp U := by
  rw [compressed_blocks,compressed_blocks,Matrix.mul_smul,Matrix.smul_mul]
  simp only [testBlock_conj Q hu]
  simp only [Matrix.mul_sum,Matrix.sum_mul,sharp_mul,sharp_adjoint,
    conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

end BabaiDiameter.LogLog.Quantum
