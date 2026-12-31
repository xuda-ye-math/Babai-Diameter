import BabaiDiameter.LogLog.QuantumComplement

/-! Coherent conjugation on a normalized matrix vector. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ F : Type*} {U : Matrix ι ι ℂ} {X : κ → Matrix ι ι ℂ}

def sharp (U : Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ := U ⊗ₖ Uᴴᵀ

def coherent [Fintype κ] (X : κ → Matrix ι ι ℂ) :
    Matrix ((κ × ι) × ι) (ι × ι) ℂ :=
  Matrix.of fun r p =>
    (Real.sqrt (Fintype.card κ) : ℂ)⁻¹ * sharp (X r.1.1) (r.1.2,r.2) p

variable [Fintype ι]

def omegaState [Fintype κ] (X : κ → Matrix ι ι ℂ) (ρ : Matrix (ι × ι) (ι × ι) ℂ) :=
  leftMarginal (coherent X * ρ * (coherent X)ᴴ)

variable [DecidableEq ι]

theorem sharp_unitary (hu : U ∈ unitaryGroup ι ℂ) :
    sharp U ∈ unitaryGroup (ι × ι) ℂ :=
  kron_unitary hu (transpose_mem_unitaryGroup_iff.mpr (Unitary.star_mem hu))

theorem sharp_ket (U V : Matrix ι ι ℂ) :
    sharp U *ᵥ ket V = ket (U * V * Uᴴ) := by
  rw [ket_right,ket_left,mulVec_mulVec,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rfl

theorem choi_leftMarginal {τ : Law (Matrix ι ι ℂ)}
    (supp : ∀ U ∈ τ.support, U ∈ unitaryGroup ι ℂ) :
    leftMarginal (choi τ) = (Fintype.card ι:ℂ)⁻¹ • (1:Matrix ι ι ℂ) := by
  ext i j
  simp only [leftMarginal,of_apply,choi,Matrix.sum_apply,Matrix.smul_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum]
  calc
    _ = ∑ U ∈ τ.support, τ.mass U • (((Fintype.card ι:ℂ)⁻¹ • (1:Matrix ι ι ℂ)) i j) :=
      Finset.sum_congr rfl fun U h => by rw [pure_first (supp U h)]
    _ = _ := by rw [← Finset.sum_smul,τ.sum_support_mass,one_smul,Matrix.smul_apply]

theorem choi_rightMarginal {τ : Law (Matrix ι ι ℂ)}
    (supp : ∀ U ∈ τ.support, U ∈ unitaryGroup ι ℂ) :
    rightMarginal (choi τ) = (Fintype.card ι:ℂ)⁻¹ • (1:Matrix ι ι ℂ) := by
  ext i j
  simp only [rightMarginal,of_apply,choi,Matrix.sum_apply,Matrix.smul_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum]
  calc
    _ = ∑ U ∈ τ.support, τ.mass U • (((Fintype.card ι:ℂ)⁻¹ • (1:Matrix ι ι ℂ)) i j) :=
      Finset.sum_congr rfl fun U h => by rw [pure_second (supp U h)]
    _ = _ := by rw [← Finset.sum_smul,τ.sum_support_mass,one_smul,Matrix.smul_apply]

variable [Fintype κ]

omit [DecidableEq ι] in
theorem coherent_block (X : κ → Matrix ι ι ℂ) (M : Matrix (ι × ι) F ℂ)
    (a : κ) (i j : ι) (f : F) :
    (coherent X * M) ((a,i),j) f =
      (Real.sqrt (Fintype.card κ) : ℂ)⁻¹ * (sharp (X a) * M) (i,j) f := by
  simp only [coherent,Matrix.mul_apply,of_apply,Finset.mul_sum,mul_assoc]

theorem card_scale (κ : Type*) [Fintype κ] (x y : ℂ) :
    star ((Real.sqrt (Fintype.card κ):ℂ)⁻¹ * x) *
      ((Real.sqrt (Fintype.card κ):ℂ)⁻¹ * y) =
      (Fintype.card κ:ℂ)⁻¹ * (star x * y) := by
  rw [star_mul',star_inv₀,Complex.star_def,Complex.conj_ofReal,mul_mul_mul_comm,← mul_inv,
    sqrt_card]

theorem coherent_isometry [Nonempty κ] (unit : ∀ a, X a ∈ unitaryGroup ι ℂ) :
    (coherent X)ᴴ * coherent X = 1 := by
  ext p q
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [conjTranspose_apply,coherent,of_apply,card_scale,← Finset.mul_sum]
  have h (a : κ) : ∑ i, ∑ j, star (sharp (X a) (i,j) p) * sharp (X a) (i,j) q =
      (1:Matrix (ι × ι) (ι × ι) ℂ) p q := by
    rw [← show (sharp (X a))ᴴ * sharp (X a) = 1 from
      mem_unitaryGroup_iff'.mp (sharp_unitary (unit a)),Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [conjTranspose_apply]
  rw [Fintype.sum_prod_type]
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀
    (show (Fintype.card κ:ℂ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_pos.ne'),one_mul]

end BabaiDiameter.LogLog.Quantum
