import BabaiDiameter.LogLog.MotherExists
import BabaiDiameter.LogLog.QuantumChainCount
import BabaiDiameter.LogLog.Exclude

/-! Fix the original model once, before any choice of subgroups. The
same integer bounds chain tests in every admissible quotient. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical

namespace Scales
variable (s : Scales)

def count := ⌈10^500*s.W⌉₊

set_option maxRecDepth 4096 in
theorem count_pos : 1 ≤ s.count := Nat.ceil_pos.mpr
  (mul_pos (pow_pos (by norm_num : (0:ℝ) < 10) _) s.Wp)

set_option maxRecDepth 4096 in
theorem count_le : (s.count:ℝ) ≤ 10^501*s.W := by
  have h := Nat.ceil_lt_add_one (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 10) 500) s.Wp.le)
  unfold count
  rw [pow_succ' (10:ℝ) 500,mul_assoc]
  have aux := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=500) (by norm_num : (1:ℝ) ≤ 10)) s.W1
  refine h.le.trans ((add_le_add le_rfl aux).trans ?_)
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans aux)

end Scales

structure World (s : Scales) where
  e : Estimates
  large : 10^600 ≤ s.q
  ready : Exclude.Ready e s
  d : Mother s
  q : ∀ f : Frame s, Quantum.QuotientModel f d.M

namespace World
variable {s : Scales} (w : World s)

include w

theorem big {i : ℕ} (le : i ≤ 600) : 10^i ≤ s.q :=
  (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) le).trans w.large

theorem count_small : (s.count:ℝ) ≤ s.W^2 := by
  rw [sq]
  exact s.count_le.trans (mul_le_mul_of_nonneg_right ((w.big (by decide)).trans
    (s.q_le.trans s.ℓ_le)) s.Wp.le)

theorem log_count : log s.count ≤ 2*s.ℓ := by
  rw [← s.logW,← show ((2:ℕ):ℝ) = 2 by norm_num,← log_pow]
  exact log_le_log (Nat.cast_pos.mpr s.count_pos) w.count_small

end World
end BabaiDiameter.LogLog
