import BabaiDiameter.Summands.Split

/-! Commuting perfect groups with no fixed vectors force exponential dimension. -/
set_option autoImplicit false
namespace BabaiDiameter.Summands
open Subgroup Module
open scoped commutatorElement
variable {G V ι : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {A : Subgroup G} {ρ : Representation ℂ G V} {W : Submodule ℂ V}

variable {B : ι → Subgroup G} [∀ i, Group.IsPerfect (B i)]

theorem rank [FiniteDimensional ℂ V] (comm : ∀ i j, i ≠ j → ⁅B i,B j⁆ = ⊥)
    (S : Finset ι) (a : ∀ i ∈ S, FreeOfFixed ρ (B i))
    (ne : W ≠ ⊥) (s : ∀ i ∈ S, Stable ρ (B i) W) :
    2 ^ S.card ≤ finrank ℂ W := by
  classical
  induction S using Finset.induction_on generalizing W with
  | empty =>
    have := Submodule.nontrivial_iff_ne_bot.mpr ne
    rw [Finset.card_empty,pow_zero]
    exact Module.finrank_pos
  | @insert i S out ih =>
    obtain ⟨U,Y,n,m,e,t⟩ := split ne (s i (Finset.mem_insert_self _ _))
      (a i (Finset.mem_insert_self _ _))
    have both (j) (hj : j ∈ S) :=
      t (B j) (comm j i (fun eq => out (eq ▸ hj))) (s j (Finset.mem_insert_of_mem hj))
    have h (j) (hj : j ∈ S) := a j (Finset.mem_insert_of_mem hj)
    rw [Finset.card_insert_of_notMem out,pow_succ,mul_two,← e]
    exact Nat.add_le_add (ih h n (fun j k => (both j k).1)) (ih h m (fun j k => (both j k).2))

end BabaiDiameter.Summands
