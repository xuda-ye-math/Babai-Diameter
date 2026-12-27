import BabaiDiameter.TransferCost.Subgroups
import BabaiDiameter.Centralizers.Reduction

/-! The chart window and coefficient window for both applications of the short model. -/
set_option autoImplicit false
namespace BabaiDiameter.CentralBounds
open Subgroup Matrix Blocks TransferCost ClassSize
open Real (log log_le_log log_nonneg log_pow exp)
open scoped commutatorElement
universe u
variable {G : Type u} [Group G] [Fintype G] [IsSimpleGroup G]
  {v : G → ℝ} {S : Finset G} {s U L C k X : ℝ} {b d m : ℕ}
  {M : G → Matrix (Fin d) (Fin d) ℂ} {N : G → Matrix (Fin m) (Fin m) ℂ}
attribute [local irreducible] Length.stretch

variable (h : Critical k X S v)
include h
omit [IsSimpleGroup G] in
theorem window {n j : ℕ} (small : j ≤ 10^10) :
    radiusScale k X * radiusScale k X ^ n * Length.stretch X ^ j ≤
      radiusScale k X ^ (n+2) := by
  have qp := h.radius_exceeds
  rw [← pow_succ',pow_succ _ (n+1)]
  exact mul_le_mul_of_nonneg_left (Length.room h.regime small) (by positivity)

omit [IsSimpleGroup G] in
theorem chart {n : ℕ} (l : n ≤ 30)
    (short : ModelAt v k X (radiusScale k X^40) M) :
    Chart (displacementBalls v) (radiusScale k X*radiusScale k X^n) (Length.stretch X) M := by
  have p := h.radius_exceeds
  exact Blocks.ofModelAt h.regime short (by positivity)
    ((window h (by decide : 300 ≤ 10^10)).trans
      (pow_le_pow_right₀ h.radius_exceeds.le (by omega)))

end BabaiDiameter.CentralBounds
