import BabaiDiameter.Models.Volume

/-! Choosing the rank threshold from the log-volume at the enlarged radius. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real Vtlean.NonVN
variable {G : Type*} [Group G] [Fintype G] {k X Y R : ℝ}
  {S : Finset G} {v : G → ℝ}

noncomputable def rankThreshold (u Y : ℝ) : ℕ := max 100000 ⌈200000 * Y / u⌉₊

theorem rankThreshold_lower (u Y : ℝ) : 100000 ≤ rankThreshold u Y := le_max_left _ _

theorem rankThreshold_strict {u : ℝ} (up : 0 < u) :
    Y < (rankThreshold u Y : ℝ) * u / 100000 := by
  have low : 200000 * Y / u ≤ (rankThreshold u Y : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have pos : 0 < (rankThreshold u Y : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (rankThreshold_lower _ _))
  linarith only [(div_le_iff₀ up).mp low,mul_pos pos up]

theorem rankThreshold_upper {u : ℝ} (up : 0 < u) (yp : 0 ≤ Y) :
    (rankThreshold u Y : ℝ) ≤ 100001 + 200000 * Y / u := by
  have ep : 0 ≤ 200000 * Y / u := by positivity
  rw [rankThreshold,Nat.cast_max,Nat.cast_ofNat]
  exact max_le (by linarith) (by linarith [Nat.ceil_lt_add_one ep])

theorem Regime.rank_bound (h : Regime k X) (yp : 0 ≤ Y) (size : Y ≤ X) :
    (rankThreshold (k * log X) Y : ℝ) ≤ X^2 := by
  have up : 1 ≤ k * log X := by linarith [h.log_high,h.parameter_bounds.1]
  have d := div_le_self (by positivity : 0 ≤ 200000 * Y) up
  apply (rankThreshold_upper h.parameter_positive yp).trans
  nlinarith [h.large]

end BabaiDiameter
