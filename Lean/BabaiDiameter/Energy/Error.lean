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

theorem grid_pos : 0 < gridSize X :=
  Nat.cast_pos (α := ℝ) |>.mp ((pow_pos h.positive 4).trans_le h.grid_count)

theorem halvings_pos : 0 < halvings k X :=
  Nat.cast_pos (α := ℝ) |>.mp ((div_pos h.parameter_positive (by norm_num)).trans_le h.halving_count)

theorem depth_pos : 0 < commutatorDepth k X :=
  Nat.cast_pos (α := ℝ) |>.mp ((mul_pos h.sqrt_k.1 h.log_pos).trans_le h.depth_count)

theorem selection_bound :
    logRange k X / gridSize X + log 17 / halvings k X +
      logRange k X / ((gridSize X : ℝ) * halvings k X) +
      logRange k X / ((commutatorDepth k X : ℝ) * halvings k X) ≤ selectionError k := by
  have xp := h.positive
  have kp := h.k_pos
  have sp := h.sqrt_k.1
  have np := h.grid_pos
  have mp := h.halvings_pos
  have ip := h.depth_pos
  have up := h.parameter_positive
  have lp := h.log_pos
  have ln : 0 ≤ logRange k X := by unfold logRange; positivity
  have a : logRange k X / gridSize X ≤ 10^42 / √k := by
    rw [div_le_div_iff₀ (by positivity) sp]
    calc
      _ ≤ 10^42 * (X^2) * X * X := by
        unfold logRange
        have b := log_le_self xp.le
        have d := h.sqrt_k.2.trans (h.big.le.trans b)
        have p := h.parameter_bounds.2
        gcongr
      _ = 10^42 * X^4 := by ring
      _ ≤ 10^42 * (gridSize X : ℝ) := mul_le_mul_of_nonneg_left h.grid_count (by positivity)
  have b : log 17 / halvings k X ≤ 3400 / √k := by
    rw [div_le_div_iff₀ (by positivity) sp]
    have low := le_mul_of_one_le_right kp.le (by linarith [h.log_high] : 1 ≤ log X)
    linarith only [low,h.sqrt_k.2,h.halving_count,
      mul_le_mul_of_nonneg_right (log_le_self (by norm_num : (0:ℝ) ≤ 17)) sp.le]
  have c : logRange k X / ((gridSize X:ℝ) * halvings k X) ≤ 10^42 / √k :=
    (div_le_div_of_nonneg_left ln (by positivity)
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1 ≤ halvings k X from mp)))).trans a
  have d : logRange k X / ((commutatorDepth k X:ℝ) * halvings k X) ≤ (200*10^42) / √k := by
    rw [div_le_div_iff₀ (by positivity) sp]
    have p := mul_le_mul h.depth_count h.halving_count (by positivity) (by positivity)
    unfold logRange
    linarith only [p]
  unfold selectionError
  apply (add_le_add (add_le_add (add_le_add a b) c) d).trans
  rw [← add_div, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) sp.le

end Regime

theorem selectionError_small {k ε : ℝ} (ep : 0 < ε) (large : (10^46 / ε)^2 ≤ k) :
    selectionError k ≤ ε := by
  have le := sqrt_le_sqrt large
  rw [sqrt_sq (by positivity)] at le
  have sp := (by positivity : 0 < (10:ℝ)^46/ε).trans_le le
  rw [selectionError,div_le_iff₀ sp, mul_comm]
  exact (div_le_iff₀ ep).mp le

end BabaiDiameter
