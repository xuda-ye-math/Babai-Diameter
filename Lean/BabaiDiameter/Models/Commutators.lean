import BabaiDiameter.Models.Action

/-! The phase of either input may be chosen separately at each commutator step. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix
open scoped Matrix.Norms.L2Operator commutatorElement
namespace UnitaryAction
variable {G : Type*} [Group G] {I : Type*} [Fintype I] [DecidableEq I]
  (U : UnitaryAction G I) (E : Matrix I I ℂ) (x y g : G) (z w : ℂ)

theorem move_right (A : Matrix I I ℂ) (ha : ‖A‖ ≤ 2) :
    ‖A * U.rep g * E‖ ≤ ‖A * E‖ + 2 * U.leak E g := by
  have eq : A * U.rep g * E - A * E * U.rep g = A * (U.rep g * E - E * U.rep g) := by
    noncomm_ring
  apply (norm_le_norm_add_norm_sub' _ (A * E * U.rep g)).trans
  rw [U.norm_right, eq]
  exact add_le_add le_rfl ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))

theorem defect_conjugate (hz : ‖z‖ = 1) :
    U.defect E (g*x*g⁻¹) z ≤ U.defect E x z + 2 * U.leak E g := by
  have eq : U.shift (g*x*g⁻¹) z = U.rep g * (U.shift x z * U.rep g⁻¹) := by
    simp only [shift, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, _root_.mul_assoc, ← map_mul, mul_inv_cancel, map_one]
  unfold defect
  rw [eq, Matrix.mul_assoc (U.rep g), U.norm_left, ← U.leak_inv E g]
  exact U.move_right E g⁻¹ _ (U.shift_norm x z hz)

theorem product_insert (he : E * E = E) (hc : ‖E‖ ≤ 1) (hz : ‖z‖ = 1) :
    ‖U.shift x z * U.shift y w * E‖ ≤
      U.defect E x z * U.defect E y w + 2 * U.leak E y := by
  let A := U.shift x z
  let B := U.shift y w
  have eq : A * B * E - A * E * (B * E) = A * (B * E - E * B * E) := by noncomm_ring
  apply (norm_le_norm_add_norm_sub' (A*B*E) (A*E*(B*E))).trans
  rw [eq]
  exact add_le_add (norm_mul_le _ _) ((norm_mul_le _ _).trans
    (mul_le_mul (U.shift_norm x z hz) (U.compression_error E y w he hc)
      (norm_nonneg _) (by norm_num)))

theorem shift_bracket : U.rep x * U.rep y - U.rep y * U.rep x =
    U.shift x z * U.shift y w - U.shift y w * U.shift x z := by
  rw [U.shift_commutes (U.shift y w) x z, ← neg_sub (U.shift y w * U.rep x) (U.rep x * U.shift y w), U.shift_commutes (U.rep x) y w,
    neg_sub]

theorem motion_commutator (he : E * E = E) (hc : ‖E‖ ≤ 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    U.motion E ⁅x,y⁆ ≤ 2 * U.defect E x z * U.defect E y w +
      4 * (U.leak E x + U.leak E y) := by
  let B := U.rep x * U.rep y - U.rep y * U.rep x
  have hb : ‖B‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [U.norm_left, U.norm_left]
    linarith [U.unit_norm x, U.unit_norm y]
  have eq : U.shift ⁅x,y⁆ 1 = B * U.rep (y*x)⁻¹ := by
    unfold B shift
    rw [one_smul, Matrix.sub_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      mul_inv_cancel, map_one, commutatorElement_def, _root_.mul_inv_rev, _root_.mul_assoc (x*y)]
  unfold motion
  rw [defect]
  rw [eq]
  apply (U.move_right E _ B hb).trans
  have step : ‖B*E‖ ≤ U.defect E x z * U.defect E y w + 2 * U.leak E y +
      (U.defect E y w * U.defect E x z + 2 * U.leak E x) := by
    unfold B
    rw [U.shift_bracket x y z w, Matrix.sub_mul]
    exact norm_sub_le_of_le (U.product_insert E x y z w he hc hz)
      (U.product_insert E y x w z he hc hw)
  rw [U.leak_inv]
  linarith only [step, U.leak_mul E y x]

theorem motion_merge (he : E * E = E) (hc : ‖E‖ ≤ 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    {L : ℝ} (hx : U.leak E x ≤ L) (hy : U.leak E y ≤ L) (hg : U.leak E g ≤ L) :
    U.motion E ⁅x,g*y*g⁻¹⁆ ≤ 2 * U.defect E x z * U.defect E y w + 24*L := by
  apply (U.motion_commutator E x _ z w he hc hz hw).trans
  have first := U.leak_mul E (g*y) g⁻¹
  rw [U.leak_inv] at first
  have pos : 0 ≤ U.defect E x z := norm_nonneg _
  have bound := mul_le_mul_of_nonneg_left (U.defect_conjugate E y g w hw) pos
  have err := mul_le_mul (U.defect_le E x z hc hz) hg (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  linarith only [bound, err, first, U.leak_mul E g y, hx, hy, hg]

end UnitaryAction
end BabaiDiameter
