import BabaiDiameter.CentralBounds.Estimate
import BabaiDiameter.CentralBounds.Factor
import BabaiDiameter.CentralBounds.Window

/-! The first centralizer bound from movement on the short model. -/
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

variable (degree : Expenses.DegreeBound.{u} C) (outer : Passes.OuterIndex.{u} b)
    (h : Critical k X S v) (p : Params.{u} C X L) (l : L^6 ≤ radiusScale k X)
    (short : ModelAt v k X (radiusScale k X^40) M)
    (long : ModelAt v k X (longRadius k X S) N)
include degree outer h p l short long

theorem first_estimate (mv : FirstMovement M v k X) :
    Centralizers.Estimate v (radiusScale k X^30)
      (factor b C * firstLoss X (log S.card) d) := by
  have qp := h.radius_exceeds
  have z := first_uniform degree p.cc h.regime h.size (chart h (n:=30) le_rfl short)
    (fun x hx ne => mv.move x
      (disp_mono (window h (n:=30) (by decide : 200 ≤ 10^10)) hx) ne)
  exact weaken (estimate degree outer h p l (by positivity) le_rfl long z)
    (combine p.cc b (div_nonneg h.optimal.1.positive.le (by positivity)) (Nat.cast_nonneg _))

end BabaiDiameter.CentralBounds
