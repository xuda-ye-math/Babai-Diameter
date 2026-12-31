import BabaiDiameter.LogLog.ScreenRetained
import BabaiDiameter.LogLog.SubgroupBill

/-! The detector is chosen independently of the counterexample. Its
fixed costs can be absorbed before choosing the scales. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

abbrev Detector := Screen.Device (1/10^244)

structure Rates (s : Scales) where
  d : Detector
  A : ℝ
  lo : 10^600 ≤ A
  ka : 10^20 * d.K ≤ A
  fa : 10^20 * d.factorBound ≤ A
  huge : A^10 ≤ s.q

namespace Rates
variable (r : Rates s)

theorem big {i : ℕ} (le : i ≤ 600) : 10^i ≤ r.A :=
  (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) le).trans r.lo

theorem high : 1000 ≤ r.A := by
  have h := r.big (by decide : 3 ≤ 600)
  norm_num at h
  exact h

theorem one : 1 ≤ r.A := by linarith only [r.high]

theorem pos : 0 < r.A := zero_lt_one.trans_le r.one

theorem Aq : r.A ≤ s.q := (le_self_pow₀ r.one (by decide : 10 ≠ 0)).trans r.huge

theorem AP : r.A ≤ s.P := r.Aq.trans (s.q_le.trans (s.ℓ_le.trans s.W_le_P))

theorem Cp : 0 < r.d.C := zero_lt_one.trans_le r.d.one

theorem ca : 10^20 * r.d.C ≤ r.A :=
  (mul_le_mul_of_nonneg_left r.d.le_factor (by positivity)).trans r.fa

theorem twoC : 2*r.d.C ≤ r.A :=
  (mul_le_mul_of_nonneg_right (by norm_num) r.Cp.le).trans r.ca

end Rates
end BabaiDiameter.LogLog
