import BabaiDiameter.CentralBounds.Estimate
import BabaiDiameter.CentralBounds.Factor
import BabaiDiameter.CentralBounds.Window

/-! The improved centralizer bound in the presence of a small common coefficient. -/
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

theorem second_estimate (sm : minCoeff M (dispBall v (radiusScale k X^10)) ≤ 1/(log X)^12) :
    Centralizers.Estimate v (radiusScale k X^8)
      (factor b C * secondLoss X (log S.card) d) := by
  have qp := h.radius_exceeds
  have xp := h.regime.log_pos
  have : Nonempty (Fin d) := ⟨⟨0,short.pos⟩⟩
  obtain ⟨ρ,st,c⟩ := (minCoeff_le_iff (by positivity)).mp sm
  have small : Commuting.Small (displacementBalls v) (radiusScale k X*radiusScale k X^8)
      (Length.stretch X) M (1/(log X)^12) :=
    ⟨ρ,st,fun x hx ne => c x
      (disp_mono (window h (n:=8) (by decide : 200 ≤ 10^10)) hx) ne⟩
  have hi : 1/(log X)^12 ≤ 1/20 := one_div_le_one_div_of_le (by norm_num)
    ((show 20 ≤ log X by linarith [h.regime.log_high]).trans
      (le_self_pow₀ (by linarith [h.regime.log_high]) (by decide)))
  have z := second_uniform degree p.cc h.regime h.size (chart h (n:=8) (by decide) short)
    small (by positivity) hi
  rw [div_pow,one_pow,← pow_mul,show 12*2 = 24 by decide,mul_one_div] at z
  exact weaken (estimate degree outer h p l (by positivity)
      (pow_le_pow_right₀ qp.le (by decide)) long z)
    (combine p.cc b (div_nonneg h.optimal.1.positive.le (by positivity)) (by positivity))

end BabaiDiameter.CentralBounds
