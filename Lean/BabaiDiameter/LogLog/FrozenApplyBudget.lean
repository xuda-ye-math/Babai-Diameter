import BabaiDiameter.LogLog.FrozenApplyPowers

/-! The parameter choices for the soluble-group orbit bound. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Freezing
open Vtlean.NonVN Real
open scoped Classical

variable {s : Scales} {R Z n k : ℕ}

structure Budget (s : Scales) (R Z : ℕ) : Prop where
  large : 10^10 ≤ Z
  lo : 100 ≤ R
  slow : R^4000 ≤ Z
  volume : (s.a.Y:ℝ) ≤ Z
  depth : (4:ℝ)^Length.total s.a.Y ≤ (Z:ℝ)
  dimension : 10^250*s.W ≤ log (R:ℝ)
  count : 64*(Length.total s.a.Y:ℝ)*(log R)^2 ≤ 10^530*s.W^3
  short : (Z:ℝ)^277 ≤ √(s.P:ℝ)
  cost : (Z:ℝ)^600*(s.short*s.W^3) ≤ (s.P:ℝ)^6
  error : 1/(s.P:ℝ)^10000 ≤ Diagonal.tiny Z 1000

theorem budget (large : 10^600 ≤ s.q) : ∃ R Z, Budget s R Z := by
  obtain ⟨n,k,e⟩ := exponents large
  have ten : 10 ≤ s.a.Y := by
    exact_mod_cast (show 10 ≤ (s.a.Y:ℝ) by linarith only [(Exclude.high s).1])
  have lo : 100 ≤ s.a.Y^n := by
    apply (show 100 ≤ s.a.Y^2 from Nat.pow_le_pow_left ten 2).trans
    exact Nat.pow_le_pow_right (by omega) ((by decide : 2 ≤ 10^7).trans e.large_n)
  refine ⟨s.a.Y^n,s.a.Y^k,?_,lo,?_,?_,?_,e.dim_log.1,?_,?_,e.model_cost,?_⟩
  · exact (Nat.pow_le_pow_left ten 10).trans (Nat.pow_le_pow_right (by omega)
      ((by decide : 10 ≤ 10^7).trans e.large_k))
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) e.ratio
  · rw [Nat.cast_pow]
    exact le_self_pow₀ (Y_one s) (ne_of_gt ((by decide : 0 < 10^7).trans_le e.large_k))
  · rw [Nat.cast_pow]
    exact (total_power s).trans (pow_le_pow_right₀ (Y_one s) e.large_k)
  · exact orbit_cost (log_nonneg (Nat.one_le_cast.mpr (by omega))) e.dim_log.2
  · apply le_sqrt_of_sq_le
    rw [← pow_mul]
    exact e.dom _ (by decide)
  · unfold Diagonal.tiny
    apply one_div_le_one_div_of_le (by
      have : 0 < s.a.Y^k := pow_pos (by omega) _
      positivity)
    apply le_trans _ (pow_le_pow_right₀ s.P1 (by decide : 2 ≤ 10000))
    rw [show (1000:ℕ) = 500*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (e.dom _ (by decide)) _

variable (b : Budget s R Z)
include b

theorem Budget.dim {d : ℕ} (pos : 0 < d) (dim : log (2*(d:ℝ)) ≤ 10^250*s.W) : d ≤ R := by
  have low := b.lo
  have high := (log_le_log_iff (by positivity : 0 < 2*(d:ℝ))
    (by exact_mod_cast (show 0 < R by omega) : 0 < (R:ℝ))).mp (dim.trans b.dimension)
  exact Nat.cast_le.mp ((le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans high)

theorem Budget.rounds : Length.total s.a.Y ≤ Z := by
  have bound : 4^Length.total s.a.Y ≤ Z := by exact_mod_cast b.depth
  exact (Nat.lt_pow_self (by decide : 1 < 4)).le.trans bound

end BabaiDiameter.LogLog.Freezing
