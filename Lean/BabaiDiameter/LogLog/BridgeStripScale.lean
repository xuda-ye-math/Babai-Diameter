import BabaiDiameter.LogLog.BridgeStripGrid

/-! Explicit strip locations and conversion between norm and squared norm budgets. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Strip
open ContinuousLinearMap

variable (N : Scale)

def base := 1/N.power 350
def gap := 1/N.power 870
def cells := ⌈N.power 518⌉₊

theorem base_pos : 0 < base N := one_div_pos.mpr (N.power_pos _)
theorem gap_pos : 0 < gap N := one_div_pos.mpr (N.power_pos _)
theorem cells_lo : N.power 518 ≤ (cells N : ℝ) := Nat.le_ceil _
theorem cells_pos : 0 < cells N := Nat.cast_pos.mp ((N.power_pos _).trans_le (cells_lo N))

theorem cells_hi : 2 * (cells N : ℝ) ≤ N.power 520 := by
  have p := N.power_mono (by decide : 1 ≤ 518)
  rw [N.power_one] at p
  have c : (cells N : ℝ) < N.power 518 + 1 := Nat.ceil_lt_add_one (N.power_pos _).le
  have h := mul_le_mul_of_nonneg_left N.R_large (N.power_pos 518).le
  rw [N.power_R] at h
  exact le_trans (by linarith only [p,N.R1,c,h] : 2 * (cells N:ℝ) ≤ N.power 519)
    (N.power_mono (by decide))

theorem center_bounds {n : ℕ} (hn : n < cells N) :
    center (base N) (gap N) n ∈ Icc (base N) (2*base N) := by
  unfold center
  have p := gap_pos N
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have k : (n:ℝ)+1 ≤ (cells N:ℝ) := by exact_mod_cast hn
    have m := (mul_le_mul_of_nonneg_right (by linarith only [k,cells_hi N] :
      2*(n:ℝ)+1 ≤ N.power 520) p.le)
    have e : N.power 520 * gap N = base N := by
      unfold gap base
      rw [← mul_div_assoc,mul_one,div_eq_div_iff (N.power_pos _).ne' (N.power_pos _).ne',
        N.power_mul,one_mul]
    linarith only [m,e]

theorem norm_budget (x : ℝ) (n : ℕ) :
    √x ≤ √N.J / N.R^n ↔ x ≤ N.J / N.power (n+n) := by
  rw [← N.power_eq,sqrt_le_iff,div_pow,sq_sqrt N.Jp.le,N.power_sq]
  exact and_iff_right (div_nonneg (sqrt_nonneg _) (N.power_pos _).le)

theorem residual_root {θ : ℝ} (hi : θ ≤ 2*base N) : √θ ≤ 2 / N.power 175 := by
  apply sqrt_le_iff.mpr
  refine ⟨div_nonneg (by norm_num) (N.power_pos _).le, hi.trans ?_⟩
  rw [div_pow,N.power_sq,base,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num) (N.power_pos _).le

theorem lip_one : N.R^(0.001:ℝ) ≤ N.R :=
  rpow_le_self_of_one_le N.R1 (by norm_num)

theorem loss : 2 * N.R^(0.001:ℝ) * N.R^(0.01:ℝ) ≤ N.R := by
  have b : 2 ≤ N.R^(1/2:ℝ) := by
    rw [← sqrt_eq_rpow]
    linarith only [N.sqrt_large]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right b (rpow_nonneg N.Rp.le _)) (rpow_nonneg N.Rp.le _)).trans
  rw [← rpow_add N.Rp,← rpow_add N.Rp]
  exact rpow_le_self_of_one_le N.R1 (by norm_num)

end Strip

end BabaiDiameter.LogLog.Bridge
