import BabaiDiameter.LogLog.BridgeJointBracket

/-! Uniform bounds for every height of the balanced commutator tree. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Road

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Joint
variable (N : Scale)

def height := Nat.clog 2 (2*N.m)
def mass (k : ℕ) := 4*(8:ℝ)^k

theorem covers : 2*N.m ≤ 2^height N := Nat.le_pow_clog (by decide) _

theorem count : (2:ℝ)^height N ≤ 4*(N.m:ℝ) := by
  have t : 1 < 2*N.m := by have := N.positive; omega
  have p : 0 < height N := Nat.clog_pos (by decide) t
  have e : (2:ℕ)^(height N).pred < 2*N.m := Nat.pow_pred_clog_lt_self _ t
  have b : (2:ℕ)^height N ≤ 4*N.m := by
    rw [← Nat.succ_pred_eq_of_pos p,pow_succ]
    omega
  exact_mod_cast b

theorem mass_one (k : ℕ) : 1 ≤ mass k := by
  unfold mass
  linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8) (n:=k)]

theorem mass_next (k : ℕ) : mass (k+1) = 8*mass k := by
  rw [mass,mass,pow_succ]
  ring

theorem mass_bound {k : ℕ} (h : k ≤ height N) : mass k ≤ N.R^(0.01:ℝ) := by
  have e := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans (count N)
  have b := pow_le_pow_left₀ (by positivity) e 3
  rw [← pow_mul,mul_comm k,pow_mul,show (2:ℝ)^3 = 8 by norm_num,mul_pow] at b
  have c : 256 ≤ exp (log N.R*0.007) :=
    le_trans (by linarith only [N.log_large]) (add_one_le_exp _)
  have m := pow_le_pow_left₀ (Nat.cast_nonneg _) N.count_exp 3
  have w := mul_le_mul c m (pow_nonneg (Nat.cast_nonneg _) _) (exp_nonneg _)
  rw [← exp_nat_mul,←exp_add,show log N.R*0.007 + ↑(3:ℕ)*(log N.R*0.001) =
      log N.R*0.01 by norm_num; ring,←rpow_def_of_pos N.Rp] at w
  unfold mass
  linarith only [w,b]

theorem growth_base : N.growth ≤ N.R^(1/8:ℝ) :=
  rpow_le_rpow_of_exponent_le N.R1 (by norm_num)

theorem displacement_bound {k : ℕ} (h : k ≤ height N) :
    mass k * N.R^(1/8:ℝ) ≤ N.R^(1/7:ℝ) := by
  apply (mul_le_mul_of_nonneg_right (mass_bound N h) (rpow_nonneg N.Rp.le _)).trans
  rw [←rpow_add N.Rp]
  exact rpow_le_rpow_of_exponent_le N.R1 (by norm_num)

theorem move_bound {k : ℕ} (h : k ≤ height N) : mass k * N.R^(1/8:ℝ) ≤ N.R :=
  (displacement_bound N h).trans (rpow_le_self_of_one_le N.R1 (by norm_num))

theorem error_bound {f : ℝ} (fp : 0 < f) :
    mass (height N) * (√f/N.R^90) ≤ √f/N.R^89 :=
  N.room_gain (by decide) ((mass_bound N le_rfl).trans
    (rpow_le_self_of_one_le N.R1 (by norm_num))) (sqrt_pos.mpr fp).le

end Joint

end BabaiDiameter.LogLog.Bridge.Road
