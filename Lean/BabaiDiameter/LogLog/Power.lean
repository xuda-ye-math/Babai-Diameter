import BabaiDiameter.LogLog.Scale
import PowerGap.Main

/-! An absolute small-order estimate with rational exponent. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Real BGT.Gap.Power
universe u

noncomputable def gapCost : ℝ := 1 / commonCoefficient ^ (1 / endpoint)

theorem gapCost_pos : 0 < gapCost :=
  one_div_pos.mpr (rpow_pos_of_pos certified_endpoint.{0}.positive _)

theorem short_diameter {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (na : ¬ IsMulCommutative G) {S : Set G} (gen : Subgroup.closure S = ⊤) :
    log ((SimpleGraph.mulCayley S).diam : ℝ) ≤ gapCost * (log (Nat.card G : ℝ)) ^ (7/20 : ℝ) := by
  obtain ⟨A,rfl⟩ := S.toFinite.exists_finset_coe
  have big : (3:ℝ) ≤ Nat.card G := by
    exact_mod_cast le_trans (by decide : 3 ≤ 9) (nine_le_order na)
  have h := one_lt_log big
  refine (endpoint_diameter A gen na).trans ?_
  rw [div_rpow (by linarith) certified_endpoint.{0}.positive.le,div_eq_mul_one_div,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le h.le (by norm_num [endpoint])) gapCost_pos.le

theorem short_diameter_window {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (na : ¬ IsMulCommutative G) {S : Set G} (gen : Subgroup.closure S = ⊤)
    {W : ℝ} (hw : 0 ≤ W) (cut : log (Nat.card G : ℝ) ≤ log 2 * W ^ (5/2:ℝ)) :
    log ((SimpleGraph.mulCayley S).diam : ℝ) ≤ gapCost * W ^ (7/8:ℝ) := by
  refine (short_diameter na gen).trans (mul_le_mul_of_nonneg_left ?_ gapCost_pos.le)
  have c := cut.trans (mul_le_of_le_one_left (rpow_nonneg hw _) (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))
  convert rpow_le_rpow (log_nonneg (by exact_mod_cast Nat.card_pos (α := G))) c
    (by norm_num : (0:ℝ) ≤ 7/20) using 1
  rw [← rpow_mul hw]
  norm_num

end BabaiDiameter.LogLog
