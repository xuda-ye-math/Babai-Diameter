import BabaiDiameter.LogLog.MotherWindow
import BabaiDiameter.LogLog.TraceGap

/-! Arithmetic of the original trace amplification. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Matrix Vtlean.NonVN Subgroup
open scoped Classical
namespace Mother
variable (s : Scales)

def radius := (s.P:ℝ)^(10^7:ℕ)
def reach := (s.P:ℝ)^(2*Trace.tests)

set_option maxRecDepth 8192

theorem Z_eq : (Z s:ℝ) = (s.P:ℝ)^20000 := Nat.cast_pow _ _

theorem mark_le : (s.a.X:ℝ) ≤ Z s := by
  rw [Z_eq]
  exact s.X_bound.trans (le_self_pow₀ s.P1 (by decide))

theorem Z_large (large : 10^600 ≤ s.q) : 10^40 ≤ Z s := by
  rw [← Nat.cast_le (α:=ℝ),Nat.cast_pow,Nat.cast_ofNat,Z_eq]
  have b := (large_floor s large).trans (s.q_le.trans (s.ℓ_le.trans s.W_le_P))
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 40 ≤ 200)).trans
    (b.trans (le_self_pow₀ s.P1 (by decide)))

theorem precision : 1/(Q s)^9 ≤ 1/(Z s:ℝ)^1000 := by
  have b := Z_pos s
  apply one_div_le_one_div_of_le (pow_pos b _)
  rw [Z_eq,Q_eq,← pow_mul,← pow_mul]
  exact pow_le_pow_right₀ s.P1 (by unfold exponent; decide)

theorem fine : 1/(Z s:ℝ)^970 ≤ 1/radius s := by
  apply one_div_le_one_div_of_le (pow_pos s.Pp _)
  rw [Z_eq,← pow_mul]
  exact pow_le_pow_right₀ s.P1 (by decide)

theorem range : radius s * (Z s:ℝ)^1500 ≤ reach s := by
  rw [Z_eq,radius,reach,← pow_mul,← pow_add]
  exact pow_le_pow_right₀ s.P1 (by unfold Trace.tests; decide)

theorem domain : (Z s:ℝ)^20000 * reach s ≤ T s := by
  rw [Z_eq,T,reach,← pow_mul,← pow_add]
  exact pow_le_pow_right₀ s.P1 (by unfold Trace.tests; decide)

theorem dimension {d : ℕ} (h : (d:ℝ) ≤ 400000*(s.a.Y:ℝ)) :
    (Fintype.card (Fin d):ℝ) ≤ (Z s:ℝ)^3 := by
  rw [Fintype.card_fin,Z_eq,← pow_mul]
  apply h.trans
  apply le_trans _ (pow_le_pow_right₀ s.P1 (by decide : 2 ≤ 20000*3))
  rw [sq]
  exact mul_le_mul (by linarith only [s.P_large]) s.Y_bound s.Yp.le s.Pp.le

theorem copies_fit : 1200000 * s.W^10 ≤ s.a.Y := by
  have wp := s.Wp
  rw [← log_le_log_iff (by positivity) s.Yp,log_mul (by norm_num) (by positivity),
      log_pow,s.logW,s.logY,Nat.cast_ofNat]
  have c : log 1200000 ≤ 1200000 := (log_le_sub_one_of_pos (by norm_num)).trans
    (sub_le_self _ zero_le_one)
  nlinarith only [c,s.ℓ_large,s.ℓpow (n:=2) (by decide),mul_le_mul_of_nonneg_left
    log_two_gt_d9.le wp.le, sq_nonneg (s.ℓ - 100)]

end Mother
end BabaiDiameter.LogLog
