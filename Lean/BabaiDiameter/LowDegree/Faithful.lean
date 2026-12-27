import BabaiDiameter.LowDegree.Spanning
import BabaiDiameter.Escape.Quotient

/-! A representation nontrivial modulo the center induces a faithful action on a simple central quotient. -/
set_option autoImplicit false
namespace BabaiDiameter.LowDegree
open Module OrbitSize Submodule ClassSize
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
universe u
variable {G H K I : Type*} [Group G] [Group H] [Field K] [Fintype I] [DecidableEq I]
  {π : H →* G} {ρ : H →* Matrix I I K} {x z : G} {m r : ℕ}

open Escape
variable [IsSimpleGroup G] (na : ¬ IsMulCommutative G) (onto : Function.Surjective π)
include na onto

theorem kill {x : H} (c : ∀ y, Commute (π x) (π y)) : π x = 1 := by
  have bot := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G)).resolve_right
    (fun ht => na (Subgroup.center_eq_top_iff.mp ht))
  apply Subgroup.mem_bot.mp
  rw [← bot]
  apply Subgroup.mem_center_iff.mpr
  intro a
  obtain ⟨y,rfl⟩ := onto a
  exact (c y).symm

theorem center (cen : π.ker ≤ Subgroup.center H) : π.ker = Subgroup.center H := by
  apply le_antisymm cen
  intro x hx
  apply MonoidHom.mem_ker.mpr
  exact kill na onto (fun y =>
    (show Commute x y from (Subgroup.mem_center_iff.mp hx y).symm).map π)

theorem faithful (cen : π.ker ≤ Subgroup.center H) (ker : ρ.ker ≤ π.ker) :
    Function.Injective (linearQuotient ρ) := by
  suffices h : Function.Injective (quotientAction ρ) from
    (LinearMap.toMatrixAlgEquiv (finBasis K (space ρ))).injective.comp h
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro q
  induction q using QuotientGroup.induction_on with
  | _ x =>
    intro hx
    have he := (central ρ x).mp hx
    apply Subgroup.mem_bot.mpr
    apply (MonoidHom.mem_ker (f:=QuotientGroup.mk' (Subgroup.center H)) (x:=x)).mp
    rw [QuotientGroup.ker_mk']
    apply cen
    apply MonoidHom.mem_ker.mpr
    apply kill na onto
    intro y
    apply projected ker
    have eq := congrArg (fun z => z * ρ x) (he y)
    rw [← map_mul,← map_mul,inv_mul_cancel_right,map_mul,map_mul] at eq
    exact eq

end BabaiDiameter.LowDegree
