import BabaiDiameter.LogLog.BridgeContractLength

/-! Invert admissible letters and undo the two normalizations in a column test. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Contract
variable {G : Type} [Group G] {d : ℕ} (U : G →* (E d ≃ₗᵢ[ℝ] E d))
  (D : E d →L[ℝ] E d) {N : Scale}

theorem unit_op (g : G) : ‖(U g).toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact (U g).norm_map x |>.le

theorem inverse_test (g : G) :
    hs2 (D.comp (U g⁻¹).toContinuousLinearMap-D) ≤ hs2 (D.comp (U g).toContinuousLinearMap-D) := by
  let T := D.comp (U g).toContinuousLinearMap-D
  have h : D.comp (U g⁻¹).toContinuousLinearMap-D = -(T.comp (U g⁻¹).toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro x
    change D (U g⁻¹ x)-D x = -(D (U g (U g⁻¹ x))-D (U g⁻¹ x))
    rw [←act_mul,mul_inv_cancel,map_one,neg_sub]
    rfl
  have e (A : E d →L[ℝ] E d) : hs2 (-A) = hs2 A := by simp [hs2]
  rw [h,e]
  exact (hs2_right _ _).trans (mul_le_of_le_one_left (hs2_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (unit_op U _)))

theorem normalized_test (g : G) :
    √(hs2 ((N.growth⁻¹ • D).comp (U g⁻¹).toContinuousLinearMap-N.growth⁻¹ • D)) ≤
      √(hs2 (D.comp (U g).toContinuousLinearMap-D)) := by
  have e : (N.growth⁻¹ • D).comp (U g⁻¹).toContinuousLinearMap-N.growth⁻¹ • D =
      N.growth⁻¹ • (D.comp (U g⁻¹).toContinuousLinearMap-D) := by rw [smul_sub]; rfl
  rw [e,hs2_smul]
  apply sqrt_le_sqrt
  exact (mul_le_of_le_one_left (hs2_nonneg _)
    (pow_le_one₀ (inv_nonneg.mpr N.growth_pos.le)
      (inv_le_one_of_one_le₀ N.growth_one))).trans (inverse_test U D g)

omit [Group G] in
theorem normalized_op (op : ‖D‖ ≤ N.growth) : ‖N.growth⁻¹ • D‖ ≤ 1 := by
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr N.growth_pos.le),
    inv_mul_le_iff₀ N.growth_pos,mul_one]
  exact op

theorem undo_norm {r : ℝ} (rp : 0 < r) (c : E d) (g t : G)
    (small : ‖(N.growth⁻¹ • D) (U g ((3*N.growth*r)⁻¹ • c)-
      U t ((3*N.growth*r)⁻¹ • c))‖ ≤ 4*(1/N.R^6)) :
    ‖D (U g c)-D (U t c)‖ ≤ 12*(r/N.R^5) := by
  have p : 0 < 3*N.growth*r := mul_pos (mul_pos (by norm_num) N.growth_pos) rp
  rw [smul_apply,map_smul,map_smul,←smul_sub,map_smul,map_sub,norm_smul,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr N.growth_pos.le),
    Real.norm_of_nonneg (inv_nonneg.mpr p.le),inv_mul_le_iff₀ N.growth_pos,
    inv_mul_le_iff₀ p] at small
  have h := N.room_gain (by decide : 5+1 ≤ 6) N.growth_sq rp.le
  apply small.trans
  exact (show 3*N.growth*r*(N.growth*(4*(1/N.R^6))) =
    12*(N.growth^2*(r/N.R^6)) by ring).trans_le
    (mul_le_mul_of_nonneg_left h (by norm_num))

end Contract

end BabaiDiameter.LogLog.Bridge
