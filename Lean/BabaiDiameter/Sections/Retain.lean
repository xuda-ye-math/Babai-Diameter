import BabaiDiameter.Sections.Generation

/-! Building a central extension by keeping only short lifts in a centralizer. -/
set_option autoImplicit false
namespace BabaiDiameter.Sections
open Subgroup Real
open scoped commutatorElement
variable {G H I : Type*} [Group G] [Group H]
variable {P : Type*} [Group P] {q : G →* P} {W : Subgroup G}
  {V : BallSystem G} {s r X Y : ℝ}

open Layers
variable [Finite G] {A : Subgroup P} {C : Subgroup G}

def Short (V : BallSystem G) (q : G →* P) (A : Subgroup P) (C : Subgroup G) (r : ℝ) : Prop :=
  ∀ a ∈ A, ∃ x ∈ V.sets r, x ∈ C ∧ q x = a

theorem retain (short : Short V q A C r) (pos : 0 ≤ r)
    (safe : ∀ x ∈ V.sets (3*r), x ∈ C → q x = 1 → x ∈ centralizer (C : Set G)) :
    ∃ W : Subgroup G, W ≤ C ∧ W.map q = A ∧ Short V q A W r ∧ Central q W := by
  let S := {x : G | x ∈ V.sets r ∧ x ∈ C ∧ q x ∈ A}
  let W := Subgroup.closure S
  have le : W ≤ C := (Subgroup.closure_le _).mpr fun _ h => h.2.1
  have cover : Short V q A W r := by
    intro a ha
    obtain ⟨x,hx,c,rfl⟩ := short a ha
    exact ⟨x,hx,Subgroup.subset_closure (show x ∈ S from ⟨hx,c,ha⟩),rfl⟩
  have eq : W.map q = A := by
    apply le_antisymm
    · apply Subgroup.map_le_iff_le_comap.mpr
      exact (Subgroup.closure_le _).mpr fun _ h => h.2.2
    · intro a ha
      obtain ⟨x,_,m,rfl⟩ := cover a ha
      exact ⟨x,m,rfl⟩
  refine ⟨W,le,eq,cover,kernel_central (V:=V) ⟨S,rfl,fun _ h => h.1⟩ pos ?_ ?_⟩
  · rw [eq]; exact cover
  · intro x hx m e
    exact centralizer_le (SetLike.coe_subset_coe.mpr le) (safe x hx (le m) e)

theorem derived_short (c : Central q W) (cover : Short V q (W.map q) W r)
    (perf : Group.IsPerfect (W.map q)) (rn : 0 ≤ r) (small : log (Nat.card G) ≤ X)
    (large : 16 ≤ Y) (le : X ≤ Y) :
    ∀ x ∈ ⁅W,W⁆, x ∈ V.sets (r*Y^3) := by
  let D := ⁅W,W⁆
  have : Group.IsPerfect D := c.tighten perf
  have s : log (Nat.card D) ≤ X :=
    (log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr D.card_le_card_group)).trans small
  have sub : D ≤ W := W.commutator_le_self
  have k (x y : D) : D.subtype ⁅x,y⁆ ∈ V.sets (2*r+2*r) := by
    obtain ⟨u,hu,m,f⟩ := cover _ ⟨x.val,sub x.property,rfl⟩
    obtain ⟨v,hv,n,g⟩ := cover _ ⟨y.val,sub y.property,rfl⟩
    change ⁅x.val,y.val⁆ ∈ V.sets (2*r+2*r)
    rw [c.replace (sub x.property) (sub y.property) m n f g]
    exact V.commutator rn rn hu hv
  exact fun x hx => V.mono (Width.central_cost rn large le)
    (Width.bounded D.subtype (by positivity) s k ⟨x,hx⟩)

end BabaiDiameter.Sections
