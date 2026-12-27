import BabaiDiameter.Basic
import PowerGap.Main

set_option autoImplicit false

/-! The diameter estimate for groups of small order. -/

namespace BabaiDiameter
open Real
universe u

variable {G : Type u} [Group G] [Finite G] [IsSimpleGroup G] {S : Set G}

theorem small_order (na : ¬ IsMulCommutative G)
    (gen : Subgroup.closure S = ⊤) {X C : ℝ} (hx : 1 ≤ X) (hc : 0 ≤ C)
    (size : log (Nat.card G) ≤ C * log X ^ 2) :
    log ((SimpleGraph.mulCayley S).diam : ℝ) ≤ 10^17 * sqrt C * log X := by
  obtain ⟨A, rfl⟩ := S.toFinite.exists_finset_coe
  apply (BGT.Gap.Power.simple_diameter A gen na).trans
  apply (mul_le_mul_of_nonneg_left (sqrt_le_sqrt size) (by positivity : (0:ℝ) ≤ 10^17)).trans_eq
  rw [sqrt_mul hc, sqrt_sq (log_nonneg hx), mul_assoc]

end BabaiDiameter
