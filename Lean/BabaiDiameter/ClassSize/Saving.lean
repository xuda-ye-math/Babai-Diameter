import BabaiDiameter.ClassSize.Lifts

/-! Keep a fixed logarithmic drop after the loss for central lifting. -/
set_option autoImplicit false
namespace BabaiDiameter.ClassSize
open Real

variable {G : Type*} [Group G] [Finite G]

theorem centralizer {x : G} (low : log (Nat.card G)/2^100 ≤ log (cen x).index) :
    log (Nat.card (cen x)) ≤ (1-1/2^100)*log (Nat.card G) := by
  have e : (Nat.card (cen x):ℝ)*(cen x).index = Nat.card G := by
    exact_mod_cast (cen x).card_mul_index
  have le := congrArg log e
  rw [log_mul (Nat.cast_pos.mpr Nat.card_pos).ne'
    (Nat.cast_pos.mpr Subgroup.index_pos).ne'] at le
  linarith only [low,le]

end BabaiDiameter.ClassSize
