import BabaiDiameter.Summands.One

/-! Summing the displacement budget over all irreducible constituents including multiplicities. -/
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

theorem sum_bound [Fintype J] {d : J → ℕ} {τ : ∀ j, UnitaryRep G (Fin (d j))}
    {U : ∀ j, Matrix I (Fin (d j)) ℂ} (h : σ.IsDecomposition τ U)
    (irr : ∀ j, (τ j).IsIrreducible) :
    ∑ i, (σ (x i)-1).frobeniusNorm^2 ≤ 8*log (Fintype.card I)*Fintype.card I := by
  simp_rw [displacement h]
  rw [sum_comm]
  have le (j) : Fintype.card (Fin (d j)) ≤ Fintype.card I := by
    rw [Fintype.card_fin,dimensions h]
    exact single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) (mem_univ j)
  apply (sum_le_sum (s:=univ) fun j _ => one comm mem (irr j) _ (le j)).trans
  simp_rw [Fintype.card_fin]
  rw [← mul_sum,← Nat.cast_sum,← dimensions h]

theorem whole [Finite G] (σ : UnitaryRep G I) :
    ∑ i, (σ (x i)-1).frobeniusNorm^2 ≤ 8*log (Fintype.card I)*Fintype.card I := by
  let : Fintype G := Fintype.ofFinite _
  obtain ⟨J,f,d,φ,hφ⟩ := UnitaryRep.exists_isCompleteFamily G
  obtain ⟨U,H⟩ := hφ.exists_isDecomposition σ (a:=fun i => multiplicity (φ i) σ) (fun _ => rfl)
  exact sum_bound comm mem H (fun j => hφ.isIrreducible j.1)

end BabaiDiameter.Summands
