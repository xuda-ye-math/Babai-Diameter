import BabaiDiameter.LogLog.BridgeRoadStages

/-! From almost invariant projected columns to two-sided differential estimates. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Road
variable {d : ℕ} (T C P : E d →L[ℝ] E d)

theorem matrix_transfer (op : ‖T‖ ≤ 1) :
    √(hs2 (T.comp C-C)) ≤
      2*√(hs2 (C-P.comp C)) + ‖C‖*√(hs2 (T.comp P-P)) := by
  let A := C-P.comp C
  have e : T.comp C-C = (T.comp A+(-A)) + (T.comp P-P).comp C := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [A,ContinuousLinearMap.comp_apply,sub_apply,add_apply,neg_apply,map_sub]
    abel
  have a : √(hs2 (T.comp A)) ≤ √(hs2 A) := by
    apply sqrt_le_sqrt
    exact (hs2_left _ _).trans (mul_le_of_le_one_left (hs2_nonneg _)
      (pow_le_one₀ (norm_nonneg _) op))
  have b : hs2 (-A) = hs2 A := by simp [hs2]
  have k := Path.hs_triangle (T.comp A) (-A)
  rw [b] at k
  rw [e]
  apply (Path.hs_triangle _ _).trans
  exact add_le_add (k.trans ((add_le_add a le_rfl).trans_eq (two_mul _).symm))
    ((sqrt_le_sqrt (hs2_right _ _)).trans_eq
      (by rw [sqrt_mul (sq_nonneg _),sqrt_sq (norm_nonneg _)]))

theorem matrix_right :
    √(hs2 (C.comp T-C)) ≤ √(hs2 (T.comp C-C)) + √(hs2 (C.comp T-T.comp C)) := by
  convert Path.hs_triangle (T.comp C-C) (C.comp T-T.comp C) using 3
  abel

end Road

namespace Scale
variable (N : Scale)

theorem grow_one : N.growth*N.R ≤ N.R^(1.1:ℝ) := by
  conv_lhs =>
    arg 2
    rw [← rpow_one N.R]
  rw [growth,←rpow_add N.Rp]
  exact rpow_le_rpow_of_exponent_le N.R1 (by norm_num)

theorem root_increase {f : ℝ} (large : N.J ≤ f) {i j : ℕ} (h : i ≤ j) :
    √N.J/N.R^j ≤ √f/N.R^i :=
  (div_le_div_of_nonneg_right (sqrt_le_sqrt large) (pow_nonneg N.Rp.le _)).trans
    (N.room_mono h (sqrt_nonneg _))

theorem ready_room {f : ℝ} (large : N.J ≤ f) :
    2*(√N.J/N.R^87) + N.growth*(√f/N.R^84) + √N.J/N.R^1140 ≤ √f/N.R^80 := by
  have a := N.root_increase large (by decide : 83 ≤ 87)
  have b := N.room_gain (by decide : 83+1 ≤ 84) N.growth_le (sqrt_nonneg f)
  have c := N.root_increase large (by decide : 83 ≤ 1140)
  have e := N.room_gain (by decide : 80+1 ≤ 83)
    (by linarith only [N.R_large] : 4 ≤ N.R) (sqrt_nonneg f)
  linarith only [a,b,c,e]

end Scale

end BabaiDiameter.LogLog.Bridge
