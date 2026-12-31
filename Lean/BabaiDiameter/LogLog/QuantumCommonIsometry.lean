import BabaiDiameter.LogLog.QuantumExtract

/-! For the common test family the coherent register records left
multiplication by each letter on the original space. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {I : Type} [Fintype I] {k : ℕ}

def commonIsometry (X : Fin k → Matrix I I ℂ) : Matrix (Fin k × I) I ℂ :=
  of fun r j => (Real.sqrt k:ℂ)⁻¹ * X r.1 r.2 j

def commonOmega (X : Fin k → Matrix I I ℂ) : Matrix (Fin k × I) (Fin k × I) ℂ :=
  (Fintype.card I:ℝ)⁻¹ • (commonIsometry X * (commonIsometry X)ᴴ)

namespace Common

theorem scale (k : ℕ) (x y : ℂ) :
    star ((Real.sqrt k:ℂ)⁻¹ * x) * ((Real.sqrt k:ℂ)⁻¹ * y) =
      (k:ℂ)⁻¹ * (star x * y) := by
  simpa only [Fintype.card_fin] using card_scale (Fin k) x y

theorem gram (X Y : Fin k → Matrix I I ℂ) :
    (commonIsometry X)ᴴ * commonIsometry Y =
      (k:ℝ)⁻¹ • ∑ a, (X a)ᴴ * Y a := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [commonIsometry,of_apply,conjTranspose_apply,scale,Matrix.smul_apply,
    Matrix.sum_apply,Matrix.mul_apply,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_natCast,← Finset.mul_sum]

theorem block_product (X Y : Fin k → Matrix I I ℂ) (a b : Fin k) :
    block (commonIsometry X * (commonIsometry Y)ᴴ) a b =
      (k:ℝ)⁻¹ • (X a * (Y b)ᴴ) := by
  ext i j
  simp only [block,submatrix_apply,Matrix.mul_apply,conjTranspose_apply,commonIsometry,
    of_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [mul_comm,scale,mul_comm (star _)]

theorem left (Z : Matrix I I ℂ) (X : Fin k → Matrix I I ℂ) :
    hat (κ:=Fin k) Z * commonIsometry X = commonIsometry (fun a => Z * X a) := by
  ext ⟨a,i⟩ j
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [hat,kronecker_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul,
    ← Finset.ite_sum_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,commonIsometry,
    of_apply,Matrix.mul_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem right (X : Fin k → Matrix I I ℂ) (Z : Matrix I I ℂ) :
    commonIsometry X * Z = commonIsometry (fun a => X a * Z) := by
  ext ⟨a,i⟩ j
  simp only [commonIsometry,of_apply,Matrix.mul_apply,Finset.mul_sum,mul_assoc]

omit [Fintype I] in
theorem sub (X Y : Fin k → Matrix I I ℂ) :
    commonIsometry X - commonIsometry Y = commonIsometry (fun a => X a - Y a) := by
  ext i j
  simp only [commonIsometry,of_apply,Matrix.sub_apply,mul_sub]

end Common

variable [DecidableEq I] [NeZero k] {X : Fin k → Matrix I I ℂ}
  (ux : ∀ a, X a ∈ unitaryGroup I ℂ)
include ux

theorem common_isometry : (commonIsometry X)ᴴ * commonIsometry X = 1 := by
  have eq (a : Fin k) : (X a)ᴴ * X a = 1 := mem_unitaryGroup_iff'.mp (ux a)
  rw [Common.gram,Finset.smul_sum]
  simpa only [Fintype.card_fin,eq] using uniform_scale (Fin k) (1:Matrix I I ℂ)

theorem common_right :
    rightMarginal (commonOmega X) = (Fintype.card I:ℂ)⁻¹ • (1:Matrix I I ℂ) := by
  have eq (a : Fin k) : X a * (X a)ᴴ = 1 := mem_unitaryGroup_iff.mp (ux a)
  have t : rightMarginal (commonIsometry X * (commonIsometry X)ᴴ) = 1 := by
    rw [right_as_sum]
    simp only [Common.block_product,eq]
    simpa only [Fintype.card_fin] using uniform_scale (Fin k) (1:Matrix I I ℂ)
  rw [commonOmega,card_smul,← t]
  ext i j
  simp only [rightMarginal,of_apply,Matrix.smul_apply,Finset.smul_sum]

end BabaiDiameter.LogLog.Quantum
