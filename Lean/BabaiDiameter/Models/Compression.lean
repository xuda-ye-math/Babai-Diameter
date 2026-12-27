import BabaiDiameter.Models.Action
import BabaiDiameter.Models.Polar
import BabaiDiameter.Foundations.LocalModel
import Shared.LinearAlgebra.Projections

/-! A compression of a unitary action has quadratic product error. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix
open scoped Matrix.Norms.L2Operator
namespace UnitaryAction
variable {G : Type*} [Group G] {I J : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] (U : UnitaryAction G I)
  {W : Matrix I J ℂ} {E : Matrix I I ℂ} {x y : G} {δ : ℝ}

noncomputable def compress (W : Matrix I J ℂ) (g : G) := Wᴴ * U.rep g * W

theorem rep_inv (x : G) : U.rep x⁻¹ = (U.rep x)ᴴ := by
  have id : U.rep x * (U.rep x)ᴴ = 1 := mem_unitaryGroup_iff.mp (U.unitary _)
  calc
    _ = U.rep x⁻¹ * (U.rep x * (U.rep x)ᴴ) := by rw [id, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]

omit [Fintype J] [DecidableEq J] in
theorem compress_inv (W : Matrix I J ℂ) (x : G) :
    U.compress W x⁻¹ = (U.compress W x)ᴴ := by
  simp only [compress, U.rep_inv, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

omit [Fintype J] in
theorem compress_one (iso : Wᴴ * W = 1) : U.compress W 1 = 1 := by
  rw [compress, map_one, Matrix.mul_one, iso]

theorem compress_norm (iso : Wᴴ * W = 1) (x : G) : (U.compress W x).opNorm ≤ 1 := by
  have a := opNorm_le_one_of_isometry iso
  have b : Wᴴ.opNorm ≤ 1 := (opNorm_conjTranspose W).trans_le a
  exact opNorm_mul_le_one (opNorm_mul_le_one b (opNorm_le_one_of_unitary (U.unitary _))) a

theorem compress_error (iso : Wᴴ * W = 1) (range : W * Wᴴ = E)
    (hx : U.leak E x ≤ δ) (hy : U.leak E y ≤ δ) :
    (U.compress W (x*y) - U.compress W x * U.compress W y).opNorm ≤ δ^2 := by
  have left : Wᴴ * E = Wᴴ := by rw [← range, ← Matrix.mul_assoc, iso, Matrix.one_mul]
  have right : E * W = W := by rw [← range, Matrix.mul_assoc, iso, Matrix.mul_one]
  have square : E * E = E := by
    calc
      _ = E * (W * Wᴴ) := by rw [range]
      _ = _ := by rw [← Matrix.mul_assoc, right, range]
  let B := (U.rep y * E - E * U.rep y) * W
  have zero : E * B = 0 := by
    unfold B
    rw [← Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc E E, square,
      ← Matrix.mul_assoc E (U.rep y), Matrix.sub_mul, Matrix.mul_assoc _ E W,
      right, sub_self]
  have id : Wᴴ * (E * U.rep x - U.rep x * E) * B =
      U.compress W (x*y) - U.compress W x * U.compress W y := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc Wᴴ E, left,
      Matrix.mul_assoc Wᴴ (U.rep x * E), Matrix.mul_assoc (U.rep x) E, zero, Matrix.mul_zero,
      Matrix.mul_zero, sub_zero]
    unfold B compress
    rw [Matrix.sub_mul, Matrix.mul_assoc _ E W, right, Matrix.mul_sub, map_mul, ← range]
    simp only [Matrix.mul_assoc]
  have a := opNorm_le_one_of_isometry iso
  have b : Wᴴ.opNorm ≤ 1 := (opNorm_conjTranspose W).trans_le a
  rw [← id, sq]
  apply opNorm_mul_le_of_le
  · apply (opNorm_mul_le_right b _).trans
    rw [opNorm_sub_comm, opNorm_eq_norm]
    exact hx
  · apply (opNorm_mul_le_left _ a).trans
    rw [opNorm_eq_norm]
    exact hy

theorem compress_scalar (iso : Wᴴ * W = 1) (range : W * Wᴴ = E) (x : G) (z : ℂ) :
    (U.compress W x - z • (1 : Matrix J J ℂ)).opNorm = ‖E * U.shift x z * E‖ := by
  rw [← opNorm_isometry_conj iso (U.compress W x - _), ← opNorm_eq_norm, ← range,
    compress, shift, Matrix.mul_sub W, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, ← Matrix.mul_assoc (W * Wᴴ) W, Matrix.mul_assoc W Wᴴ W, iso, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

end UnitaryAction
end BabaiDiameter
