import BabaiDiameter.Summands.Fixed
import BabaiDiameter.Blocks.Weight

/-! A logarithmic bound on the number of components acting nontrivially on one summand. -/
set_option autoImplicit false
namespace BabaiDiameter.Summands
open Subgroup Module
open scoped commutatorElement
variable {G V ι : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {A : Subgroup G} {ρ : Representation ℂ G V} {W : Submodule ℂ V}
open Matrix UnitaryRep Finset
variable {I J : Type*} [Fintype I] [DecidableEq I] {σ : UnitaryRep G I}
  {B : ι → Subgroup G} {x : ι → G}

open Real
theorem active [∀ i, (B i).Normal] [∀ i, Group.IsPerfect (B i)]
    (irr : σ.IsIrreducible) (comm : ∀ i j, i ≠ j → ⁅B i,B j⁆ = ⊥)
    (mem : ∀ i, x i ∈ B i) (d : ℕ) (le : Fintype.card I ≤ d)
    (S : Finset ι) (act : ∀ i ∈ S, σ (x i) ≠ 1) :
    (S.card:ℝ) ≤ 2 * log d := by
  have t := (count irr comm mem S act).trans le
  have k := log_le_log (Nat.cast_pos.mpr (by positivity : 0 < (2:ℕ)^S.card)) (Nat.cast_le.mpr t)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at k
  linarith only [k,mul_le_mul_of_nonneg_left Vtlean.NonVN.half_le_log_two
    (Nat.cast_nonneg (α:=ℝ) S.card)]

end BabaiDiameter.Summands
