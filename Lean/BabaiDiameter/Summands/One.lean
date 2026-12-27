import BabaiDiameter.Summands.Additivity
import BabaiDiameter.Summands.Bound

/-! A displacement budget on one irreducible constituent. -/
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
variable [Fintype ι] [∀ i, (B i).Normal] [∀ i, Group.IsPerfect (B i)]
  (comm : ∀ i j, i ≠ j → ⁅B i,B j⁆ = ⊥) (mem : ∀ i, x i ∈ B i)
include comm mem

theorem one (irr : σ.IsIrreducible) (d : ℕ) (le : Fintype.card I ≤ d) :
    ∑ i, (σ (x i)-1).frobeniusNorm^2 ≤ 8*log d*Fintype.card I := by
  classical
  let S := univ.filter (fun i => σ (x i) ≠ 1)
  have eq : ∑ i, (σ (x i)-1).frobeniusNorm^2 = ∑ i ∈ S, (σ (x i)-1).frobeniusNorm^2 := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi n
    have t : σ (x i) = 1 := by_contra (fun c => n (mem_filter.mpr ⟨hi,c⟩))
    rw [t,sub_self,frobeniusNorm_zero,zero_pow (by decide : 2 ≠ 0)]
  rw [eq]
  apply (sum_le_sum fun i _ => four σ (x i)).trans
  rw [sum_const,nsmul_eq_mul]
  have b := active irr comm mem d le S (fun _ h => (mem_filter.mp h).2)
  linarith only [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))]

end BabaiDiameter.Summands
