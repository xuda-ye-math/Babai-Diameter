import BabaiDiameter.Sections.Witness
import BabaiDiameter.Sections.Perfect

/-! The short central extension for the factors left after the two local actions. -/
set_option autoImplicit false
namespace BabaiDiameter.Sections
open Subgroup Real
open scoped commutatorElement
variable {G H I : Type*} [Group G] [Group H]
variable {P : Type*} [Group P] {q : G →* P} {W : Subgroup G}
  {V : BallSystem G} {s r X Y : ℝ}

theorem safe_radius (sn : 0 ≤ s) (large : 16 ≤ Y) :
    3*(s*Y^20*Y^3) ≤ s*Y^30 := by
  have yn : 0 ≤ Y := by linarith
  have h : 3 ≤ Y^7 :=
    (show 3 ≤ Y by linarith).trans (le_self_pow₀ (by linarith) (by decide))
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ s*Y^23 by positivity)]

end BabaiDiameter.Sections
