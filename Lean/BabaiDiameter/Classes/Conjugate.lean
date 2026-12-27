import BabaiDiameter.Classes.Schur

/-! Commutators are unchanged by the subtraction of scalar parts. -/
set_option autoImplicit false
namespace BabaiDiameter.Classes
open Matrix Finset Moments UnitaryRep Width
open scoped commutatorElement ComplexConjugate
open Real (log log_nonneg log_mul log_pow log_le_log log_lt_log log_le_sub_one_of_pos)
variable {G H P I : Type*} [Group G] [Group H] [Group P] [Fintype I] [DecidableEq I]
  {ρ : UnitaryRep G I} {x y z : G} {X s : ℝ} {A B : Matrix I I ℂ}

theorem deviation (ρ : UnitaryRep G I) (x y : G) :
    (ρ ⁅x,y⁆ - 1).frobeniusNorm =
      (dev ρ x * dev ρ y - dev ρ y * dev ρ x).frobeniusNorm := by
  have e : ρ ⁅x,y⁆ = Motion.bracket (ρ x) (ρ y) := by
    rw [commutatorElement_def,map_mul,map_mul,map_mul,ρ.apply_inv,ρ.apply_inv]
    rfl
  rw [e,Motion.bracket_norm (ρ.mem_unitaryGroup x) (ρ.mem_unitaryGroup y)]
  congr 1
  simp only [dev,Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,smul_sub,smul_smul]
  rw [mul_comm (ratio ρ x) (ratio ρ y)]
  abel

theorem dev_conj (ρ : UnitaryRep G I) (g y : G) :
    dev ρ (g*y*g⁻¹) = ρ g * dev ρ y * ρ g⁻¹ := by
  rw [dev,dev,ratio,ratio,ρ.character_conj,map_mul,map_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,← map_mul ρ g g⁻¹,mul_inv_cancel,map_one]

theorem comm_bound (ρ : UnitaryRep G I) [Nonempty I] (x y g : G) :
    energy ρ ⁅x,g*y*g⁻¹⁆ ≤
      2 * (dev ρ x * ρ g * dev ρ y).frobeniusNorm^2 +
      2 * (dev ρ y * ρ g⁻¹ * dev ρ x).frobeniusNorm^2 := by
  apply (lower ρ _).trans
  rw [deviation,dev_conj]
  apply (pow_le_pow_left₀ (frobeniusNorm_nonneg _) (frobeniusNorm_sub_le _ _) 2).trans
  rw [← Matrix.mul_assoc (dev ρ x),← Matrix.mul_assoc (dev ρ x),
    frobeniusNorm_mul_coisometry _ (ρ.mul_conjTranspose_self g⁻¹),
    Matrix.mul_assoc (ρ g),Matrix.mul_assoc (ρ g),
    frobeniusNorm_isometry_mul (ρ.conjTranspose_mul_self g)]
  nlinarith only [sq_nonneg ((dev ρ x * ρ g * dev ρ y).frobeniusNorm -
    (dev ρ y * ρ g⁻¹ * dev ρ x).frobeniusNorm)]

end BabaiDiameter.Classes
