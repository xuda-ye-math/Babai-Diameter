import BabaiDiameter.Energy.Parameters
import BabaiDiameter.Energy.Range

/-! A single explicit loss for the three grid directions. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real
noncomputable def selectionError (k : ℝ) := 10^46 / √k

namespace Regime
variable {k X : ℝ} (h : Regime k X)
include h

theorem k_pos : 0 < k := by linarith [h.lower]

theorem sqrt_k : 0 < √k ∧ √k ≤ k :=
  ⟨sqrt_pos.mpr h.k_pos, sqrt_le_iff.mpr ⟨h.k_pos.le, by nlinarith [h.lower]⟩⟩

theorem halvings_pos : 0 < halvings k X :=
  Nat.cast_pos (α := ℝ) |>.mp ((div_pos h.parameter_positive (by norm_num)).trans_le h.halving_count)

theorem depth_pos : 0 < commutatorDepth k X :=
  Nat.cast_pos (α := ℝ) |>.mp ((mul_pos h.sqrt_k.1 h.log_pos).trans_le h.depth_count)

end Regime

end BabaiDiameter
