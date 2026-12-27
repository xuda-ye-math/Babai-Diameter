import Shared.LinearAlgebra.TraceNorm

/-! Polar correction of near-isometries. The square-root estimate follows from
the expansion of the squared norm of a vector plus a positive operator on it. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

theorem sqrt_near_one (ha : A.PosSemidef) :
    (1 - A.sqrt).opNorm ≤ (1 - A).opNorm := by
  apply opNorm_le_bound (opNorm_nonneg _)
  intro v
  let w := (1 - A.sqrt) *ᵥ v
  have eq : w + A.sqrt *ᵥ w = (1 - A) *ᵥ v := by
    unfold w
    rw [mulVec_mulVec, ← Matrix.add_mulVec, Matrix.mul_sub, Matrix.mul_one, ha.sqrt_mul_self]
    congr 1
    abel
  apply le_trans _ (l2Norm_mulVec_le _ _)
  rw [← eq]
  have pos := (posSemidef_sqrt A).re_dotProduct_nonneg w
  change l2Norm w ≤ _
  rw [← sq_le_sq₀ (l2Norm_nonneg _) (l2Norm_nonneg _), l2Norm_add_sq]
  linarith [sq_nonneg (l2Norm (A.sqrt *ᵥ w))]

noncomputable def polarUnitary (A : Matrix I I ℂ) : Matrix I I ℂ :=
  (exists_polar_unitary A).choose

theorem polar_unitary (A : Matrix I I ℂ) : polarUnitary A ∈ unitaryGroup I ℂ :=
  (exists_polar_unitary A).choose_spec.1

theorem polar_factor (A : Matrix I I ℂ) : A = polarUnitary A * (Aᴴ * A).sqrt :=
  (exists_polar_unitary A).choose_spec.2

theorem polar_error (A : Matrix I I ℂ) :
    (polarUnitary A - A).opNorm ≤ (1 - Aᴴ * A).opNorm := by
  calc
    _ = (polarUnitary A * (1 - (Aᴴ * A).sqrt)).opNorm := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← polar_factor]
    _ = (1 - (Aᴴ * A).sqrt).opNorm := opNorm_unitary_mul (polar_unitary A) _
    _ ≤ _ := sqrt_near_one (posSemidef_conjTranspose_mul_self _)

theorem polar_one : polarUnitary (1 : Matrix I I ℂ) = 1 := by
  have eq := polar_factor (1 : Matrix I I ℂ)
  rwa [conjTranspose_one, Matrix.one_mul, Matrix.sqrt_one, Matrix.mul_one, eq_comm] at eq

theorem polar_adjoint_factor (A : Matrix I I ℂ) :
    Aᴴ = (polarUnitary A)ᴴ * ((Aᴴ)ᴴ * Aᴴ).sqrt := by
  let U := polarUnitary A
  let R := (Aᴴ * A).sqrt
  have fac : A = U * R := polar_factor _
  have adj : Aᴴ = R * Uᴴ := by
    conv_lhs => rw [fac, conjTranspose_mul]
    rw [show Rᴴ = R from conjTranspose_sqrt _]
  have iso : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp (polar_unitary _)
  have sqrt : (A * Aᴴ).sqrt = U * R * Uᴴ := by
    apply ((posSemidef_sqrt (Aᴴ * A)).mul_mul_conjTranspose_same U).sqrt_eq_of_mul_self_eq
    change U * R * Uᴴ * (U * R * Uᴴ) = _
    calc
      _ = U * R * (Uᴴ * U) * R * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * R * (R * Uᴴ) := by rw [iso,Matrix.mul_one, Matrix.mul_assoc (U*R)]
      _ = _ := by rw [← fac,← adj]
  rw [conjTranspose_conjTranspose, sqrt, ← Matrix.mul_assoc, ← Matrix.mul_assoc, iso,
    Matrix.one_mul, ← adj]

theorem polar_adjoint (small : (1 - (Aᴴ)ᴴ * Aᴴ).opNorm < 1) :
    polarUnitary Aᴴ = (polarUnitary A)ᴴ := by
  have lt := (sqrt_near_one (posSemidef_conjTranspose_mul_self Aᴴ)).trans_lt small
  rw [opNorm_eq_norm] at lt
  have unit := isUnit_one_sub_of_norm_lt_one lt
  rw [sub_sub_cancel] at unit
  apply unit.mul_left_inj.mp
  rw [← polar_factor, ← polar_adjoint_factor]

end BabaiDiameter
