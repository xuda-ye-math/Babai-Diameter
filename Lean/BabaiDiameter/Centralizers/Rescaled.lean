import BabaiDiameter.ShortClass.Lower
import BabaiDiameter.Conclusion.Combine
import BabaiDiameter.Linear.Movement

/-! The displacement ball at the twentieth power as a generating neighbourhood. -/
set_option autoImplicit false
namespace BabaiDiameter.Centralizers
open Matrix Real Natural ShortClass Motion
variable {G : Type*} [Group G] [Fintype G]
  {k X : ℝ} {S : Finset G} {v : G → ℝ}

variable (h : Critical k X S v)
include h

noncomputable def neighbourhood :=
  (displacementBalls v).dilate (b:=radiusScale k X^20) (pow_nonneg (zero_le_one.trans h.radius_exceeds.le) 20)

theorem sets (r : ℝ) :
    (neighbourhood h).sets r = dispBall v (r * radiusScale k X^20) := rfl

theorem unit : (neighbourhood h).sets 1 = dispBall v (radiusScale k X^20) := by
  rw [sets,one_mul]

theorem generated : Subgroup.closure ((neighbourhood h).sets 1 : Set G) = ⊤ := by
  rw [unit]
  apply top_unique
  have le : S ⊆ dispBall v (radiusScale k X^20) := by
    rw [h.first]
    exact disp_mono (one_le_pow₀ h.radius_exceeds.le)
  exact h.optimal.1.generates.ge.trans (Subgroup.closure_mono le)

theorem lower : log S.card ≤ volume (neighbourhood h) 1 := by
  rw [volume,unit]
  exact h.log_volume (one_le_pow₀ h.radius_exceeds.le)

theorem tenth_fit : X^10 * radiusScale k X^20 ≤ radiusScale k X^30 := by
  have p := h.radius_exceeds
  calc
    _ ≤ radiusScale k X * radiusScale k X^20 := mul_le_mul_of_nonneg_right
      (h.regime.dominates_fixed (by norm_num)) (by positivity)
    _ = radiusScale k X^21 := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ p.le (by norm_num)

end BabaiDiameter.Centralizers
