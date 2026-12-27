import Shared.LinearAlgebra.OperatorNormBounds
import BabaiDiameter.Basic

/-! Quantitative commutation and displacement on a projection. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Vtlean.NonVN
open scoped Matrix.Norms.L2Operator commutatorElement

structure UnitaryAction (G : Type*) [Group G] (I : Type*) [Fintype I] [DecidableEq I] where
  rep : G →* Matrix I I ℂ
  unitary : ∀ x, rep x ∈ unitaryGroup I ℂ

namespace UnitaryAction
variable {G : Type*} [Group G] {I : Type*} [Fintype I] [DecidableEq I]
  (U : UnitaryAction G I) (E : Matrix I I ℂ) (x y : G) (z : ℂ)

noncomputable def leak (g : G) : ℝ := ‖U.rep g * E - E * U.rep g‖

noncomputable def shift (g : G) (c : ℂ) := U.rep g - c • (1 : Matrix I I ℂ)

noncomputable def defect (g : G) (c : ℂ) : ℝ := ‖U.shift g c * E‖

noncomputable def motion (g : G) : ℝ := U.defect E g 1

theorem unit_norm : ‖U.rep x‖ ≤ 1 := by
  rw [← opNorm_eq_norm]
  exact opNorm_le_one_of_unitary (U.unitary _)

theorem norm_left (A : Matrix I I ℂ) : ‖U.rep x * A‖ = ‖A‖ := by
  rw [← opNorm_eq_norm, opNorm_unitary_mul (U.unitary _), opNorm_eq_norm]

theorem norm_right (A : Matrix I I ℂ) : ‖A * U.rep x‖ = ‖A‖ := by
  rw [← opNorm_eq_norm, opNorm_mul_unitary _ (U.unitary _), opNorm_eq_norm]

theorem leak_inv : U.leak E x⁻¹ = U.leak E x := by
  unfold leak
  rw [← U.norm_left x (U.rep x⁻¹ * E - E * U.rep x⁻¹), ← U.norm_right x (_ * _)]
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mul,
    Matrix.sub_mul, Matrix.mul_assoc (U.rep x), Matrix.mul_assoc E, ← map_mul, inv_mul_cancel,
    map_one, Matrix.mul_one, norm_sub_rev]

theorem leak_mul : U.leak E (x*y) ≤ U.leak E x + U.leak E y := by
  unfold leak
  rw [map_mul, show U.rep x * U.rep y * E - E * (U.rep x * U.rep y) =
    (U.rep x * E - E * U.rep x) * U.rep y +
      U.rep x * (U.rep y * E - E * U.rep y) by noncomm_ring]
  exact (norm_add_le _ _).trans_eq (by rw [U.norm_right, U.norm_left])

theorem leak_word {A : Finset G} {L r : ℝ} (hr : 0 ≤ r) (hn : 0 ≤ L)
    (letters : ∀ g ∈ A, U.leak E g ≤ L) {g : G} (word : g ∈ ball A r) :
    U.leak E g ≤ r * L := by
  obtain ⟨w,hw,len,rfl⟩ := (mem_ball_iff hr).mp word
  refine le_trans ?_ (mul_le_mul_of_nonneg_right len hn)
  clear len word
  induction w with
  | nil => simp [leak]
  | cons a w ih =>
    rw [List.forall_mem_cons] at hw
    have step : U.leak E a ≤ L := by
      rcases hw.1 with h|h
      · exact letters a h
      · rw [← U.leak_inv E a]
        exact letters _ h
    rw [List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact (U.leak_mul _ _ _).trans (add_le_add step (ih hw.2))

theorem shift_norm (hz : ‖z‖ = 1) : ‖U.shift x z‖ ≤ 2 := by
  unfold shift
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, hz, one_mul, ← opNorm_eq_norm (1 : Matrix I I ℂ)]
  linarith [U.unit_norm x, opNorm_one_le (n := I) (𝕜 := ℂ)]

theorem defect_le (hc : ‖E‖ ≤ 1) (hz : ‖z‖ = 1) : U.defect E x z ≤ 2 := by
  apply (norm_mul_le _ _).trans
  exact (mul_le_of_le_one_right (norm_nonneg _) hc).trans (U.shift_norm x z hz)

theorem motion_one : U.motion E 1 = 0 := by simp [motion,defect,shift]

theorem motion_inv : U.motion E x⁻¹ = U.motion E x := by
  simp only [motion,defect,shift,one_smul]
  rw [← U.norm_left x ((U.rep x⁻¹ - 1)*E), ← Matrix.mul_assoc, Matrix.mul_sub,
    ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one, ← neg_sub, Matrix.neg_mul, norm_neg]

theorem motion_mul : U.motion E (x*y) ≤ U.motion E x + U.motion E y := by
  simp only [motion,defect,shift,one_smul,map_mul]
  rw [show (U.rep x * U.rep y - 1) * E = (U.rep x - 1) * E + U.rep x * ((U.rep y - 1) * E)
    by noncomm_ring]
  exact (norm_add_le _ _).trans_eq (by rw [U.norm_left])

theorem shift_commutes : U.shift x z * E - E * U.shift x z = U.rep x * E - E * U.rep x := by
  simp only [shift, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]
  abel

theorem compression_error (he : E * E = E) (hc : ‖E‖ ≤ 1) :
    ‖U.shift x z * E - E * U.shift x z * E‖ ≤ U.leak E x := by
  have eq : U.shift x z * E - E * U.shift x z * E =
      (U.rep x * E - E * U.rep x) * E := by
    rw [← U.shift_commutes E x z, Matrix.sub_mul, Matrix.mul_assoc (U.shift x z), he]
  rw [eq]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hc)

theorem defect_compression (he : E * E = E) (hc : ‖E‖ ≤ 1) :
    U.defect E x z ≤ ‖E * U.shift x z * E‖ + U.leak E x :=
  (norm_le_norm_add_norm_sub' (U.shift x z * E) (E * U.shift x z * E)).trans
    (add_le_add le_rfl (U.compression_error E x z he hc))

end UnitaryAction
end BabaiDiameter
