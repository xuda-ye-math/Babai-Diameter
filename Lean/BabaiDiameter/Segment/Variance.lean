import BabaiDiameter.Segment.Short

/-! Retained second moment after the first truncation. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real Radial
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] [IsSimpleGroup G]
  {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : FailedWindow k X S v R A r} {s : h.Selected i j m}

theorem Regime.inv_square {k X : ℝ} (reg : Regime k X) :
    1 / (radiusScale k X ^ 700)^2 ≤ selectionError k := by
  apply le_trans _ reg.inverse_le_error
  apply one_div_le_one_div_of_le reg.positive
  rw [← pow_mul]
  exact (show X ≤ radiusScale k X by
    simpa only [pow_one] using reg.dominates_fixed (m:=1) (by norm_num)).trans
      (le_self_pow₀ (by linarith only [reg.scale_large]) (by decide))

namespace FailedWindow.Selected
variable (s : h.Selected i j m) (small : selectionError k ≤ 1/100)
include small

theorem uncut_lower : (1-selectionError k)*s.value ≤ Radial.energy s.stepLaw s.uncut := by
  rw [uncut,Radial.variance,mean_jump,complexVector_norm,energy_jump]
  have le := pow_le_pow_left₀ (l2Norm_nonneg _) (s.drift small) 2
  rw [div_pow,sq_sqrt s.value_nonneg] at le
  change _ ≤ s.value - _
  have up := mul_le_mul_of_nonneg_left h.critical.regime.inv_square s.value_nonneg
  rw [← mul_div_assoc,mul_one] at up
  linarith only [le,up]

theorem short_lower (tiny : selectionError k ≤ 1/10^20) :
    79/100*s.value ≤ Radial.energy s.stepLaw s.short := by
  linarith only [s.uncut_lower small,energy_near s.stepLaw s.uncut s.short,
    s.short_error small,mul_le_mul_of_nonneg_right tiny s.value_nonneg,s.value_nonneg]

end FailedWindow.Selected

namespace CutData
variable (c : CutData s l)

omit [IsSimpleGroup G] in
include c in
theorem scale_large : 10^20 ≤ l := h.critical.regime.scale_large.trans
  ((le_self_pow₀ h.critical.radius_exceeds.le (by decide : 20 ≠ 0)).trans c.lower)

omit [IsSimpleGroup G] in
include c in
theorem floor_bounds : 99/100*l ≤ (⌊l⌋₊:ℝ) ∧ (⌊l⌋₊:ℝ) ≤ l := by
  have lp := zero_lt_one.trans c.large
  exact ⟨by linarith only [c.scale_large,Nat.lt_floor_add_one l],Nat.floor_le lp.le⟩

end CutData
end BabaiDiameter
