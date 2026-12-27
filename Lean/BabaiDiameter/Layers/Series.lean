import BabaiDiameter.Foundations.Conjugates

/-! The derived series of a subgroup, kept inside its ambient group. -/
set_option autoImplicit false
namespace BabaiDiameter.Layers
open Subgroup Real
open scoped commutatorElement
variable {G : Type*} [Group G]

def term (W : Subgroup G) : ℕ → Subgroup G
  | 0 => W
  | i+1 => ⁅term W i,term W i⁆

variable (W : Subgroup G)

@[simp] theorem zero : term W 0 = W := rfl

theorem succ (i : ℕ) : term W (i+1) = ⁅term W i,term W i⁆ := rfl

theorem decreasing : Antitone (term W) :=
  antitone_nat_of_succ_le fun i => (term W i).commutator_le_self

theorem le (i : ℕ) : term W i ≤ W := decreasing W (Nat.zero_le i)

instance normal [W.Normal] (i : ℕ) : (term W i).Normal := by
  induction i with
  | zero => exact ‹W.Normal›
  | succ i ih => rw [succ]; exact commutator_normal _ _

theorem map {A : Type*} [Group A] (f : G →* A) (i : ℕ) :
    (term W i).map f = term (W.map f) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [succ,succ,map_commutator,ih]

theorem top (i : ℕ) : term (⊤ : Subgroup G) i = Subgroup.derivedSeries G i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [succ,Subgroup.derivedSeries_succ,ih]

theorem inside (i : ℕ) : (Subgroup.derivedSeries W i).map W.subtype = term W i := by
  rw [← top,map,Subgroup.map_top,Subgroup.range_subtype]

theorem of_soluble [Group.IsSolvable W] : ∃ i : ℕ, term W i = ⊥ := by
  obtain ⟨i,h⟩ := Group.IsSolvable.solvable (G:=W)
  exact ⟨i,by rw [← inside,h,Subgroup.map_bot]⟩

theorem add (i j : ℕ) : term W (i+j) = term (term W i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc,succ,succ,ih]


end BabaiDiameter.Layers
