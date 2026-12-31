import BabaiDiameter.LogLog.BridgeDirectionTaylor

/-! A single choice of sample count and uniform room in the smoothing scales. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Scale
variable (N : Scale)

def samples := ⌈N.power 500⌉₊

theorem samples_lower : N.power 500 ≤ (N.samples:ℝ) := Nat.le_ceil _
theorem samples_min : 1 ≤ N.samples := Nat.cast_pos.mp ((N.power_pos _).trans_le N.samples_lower)

theorem samples_upper : (N.samples:ℝ) ≤ N.power 501 := by
  have a : (N.samples:ℝ) < N.power 500 + 1 := Nat.ceil_lt_add_one (N.power_pos _).le
  have b := mul_le_mul_of_nonneg_left N.R_large (N.power_pos 500).le
  rw [N.power_R] at b
  have c := N.power_mono (by decide : 1 ≤ 500)
  rw [N.power_one] at c
  linarith only [a,b,c,N.R1]

theorem power_absorb {r : ℝ} (h : r ≤ N.R) (k : ℕ) : r * N.power k ≤ N.power (k+1) :=
  (mul_le_mul_of_nonneg_right h (N.power_pos _).le).trans_eq
    (by rw [mul_comm,N.power_R])

theorem small_motion {r : ℝ} (rp : 0 < r) (hi : r ≤ N.R^(0.4:ℝ)) :
    100 * N.R^(0.001:ℝ)*r ≤ N.power 3 / 2 := by
  have p : r ≤ N.R := hi.trans (rpow_le_self_of_one_le N.R1 (by norm_num))
  have k := mul_le_mul (Strip.lip_one N) p rp.le N.Rp.le
  rw [← sq,← N.power_eq] at k
  linarith only [k,N.power_absorb (by linarith only [N.R_large] : 200 ≤ N.R) 2]

namespace Window
variable {N : Scale} {σ ε t : ℝ} (w : N.Window σ ε t)
include w

theorem time_lower : N.power 2300 ≤ 2*t*N.J := by
  apply (N.low_square w.1).trans
  exact mul_le_mul_of_nonneg_right (by linarith only [w.2.2.2.2.1]) N.Jp.le

theorem time_root : N.power 1150 ≤ 2*√t*√N.J := by
  apply w.1.trans
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt w.tp.le]
  linarith only [w.2.2.2.2.1,w.tp]

theorem solve_ratio : (1+ε)/ε ≤ 2*N.R := by
  rw [div_eq_mul_inv]
  exact mul_le_mul (by linarith only [w.e1]) (w.inv.trans N.A_le)
    (inv_nonneg.mpr w.ep.le) (by norm_num)

theorem solve_motion {x : ℝ} (xp : 0 ≤ x) (xs : x ≤ N.power 3) :
    (1+ε)/ε * x ≤ N.power 5 := by
  apply (mul_le_mul w.solve_ratio xs xp (mul_nonneg (by norm_num) N.Rp.le)).trans
  rw [mul_assoc, mul_comm N.R, N.power_R]
  exact N.power_absorb (by linarith only [N.R_large]) 4

end Window
end Scale

end BabaiDiameter.LogLog.Bridge
