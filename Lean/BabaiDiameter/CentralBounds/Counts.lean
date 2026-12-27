import BabaiDiameter.CentralBounds.First
import BabaiDiameter.CentralBounds.Second

/-! Both inequalities required by the final comparison for groups with a dense natural cover. -/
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

theorem counts {H K W : Type*} [Group H] [Field K] [Fintype K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {π : H →* G} {ρ : H →* (W ≃ₗ[K] W)} (a : Natural.DenseCover π ρ)
    (huge : 10^460 ≤ k) (fit : 10^26*factor b C ≤ k)
    (dim : (d:ℝ)*(k*log X) ≤ 300001*log (S.card:ℝ)*BabaiDiameter.allowance X) :
    Counts M v k X (log S.card) Motion.gapMargin (factor b C) :=
  Centralizers.reduction h a huge (factor_large p.cc b) fit short dim
    (first_estimate degree outer h p l short long)
    (second_estimate degree outer h p l short long)

end BabaiDiameter.CentralBounds
