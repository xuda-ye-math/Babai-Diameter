import BabaiDiameter.Sections.Simple
import BabaiDiameter.Width.CentralCover

/-! Central kernels inside a subgroup allow choices of lifts in commutators. -/
set_option autoImplicit false
namespace BabaiDiameter.Sections
open Subgroup Real
open scoped commutatorElement
variable {G H I : Type*} [Group G] [Group H]

variable {P : Type*} [Group P] {q : G →* P} {W : Subgroup G}

def Central (q : G →* P) (W : Subgroup G) : Prop :=
  q.ker ⊓ W ≤ centralizer (W : Set G)

variable (c : Central q W)
include c

theorem Central.restricted : (q.comp W.subtype).ker ≤ Subgroup.center W := by
  intro x hx
  apply mem_center_iff.mpr
  intro y
  exact Subtype.ext (mem_centralizer_iff.mp (c (show x.val ∈ q.ker ⊓ W from ⟨hx,x.property⟩))
    y.val y.property)

theorem Central.replace {x y a b : G} (hx : x ∈ W) (hy : y ∈ W)
    (ha : a ∈ W) (hb : b ∈ W) (ex : q a = q x) (ey : q b = q y) :
    ⁅x,y⁆ = ⁅a,b⁆ := by
  have eq := Width.replace c.restricted (x:=⟨x,hx⟩) (y:=⟨y,hy⟩)
    (a:=⟨a,ha⟩) (b:=⟨b,hb⟩) ex ey
  exact congrArg W.subtype eq

theorem Central.tighten (h : Group.IsPerfect (W.map q)) :
    Group.IsPerfect (⁅W,W⁆ : Subgroup G) := by
  have onto : ⁅W,W⁆.map q = W.map q := by rw [Subgroup.map_commutator,commutator_eq_self]
  have sub : ⁅W,W⁆ ≤ W := W.commutator_le_self
  have choose (x : G) (hx : x ∈ W) : ∃ a ∈ ⁅W,W⁆, q a = q x :=
    Subgroup.mem_map.mp (onto.symm ▸ (show q x ∈ W.map q from ⟨x,hx,rfl⟩))
  apply Subgroup.isPerfect_iff.mpr
  apply le_antisymm (Subgroup.commutator_le_self _)
  apply commutator_le.mpr
  intro x hx y hy
  obtain ⟨a,ha,ex⟩ := choose x hx
  obtain ⟨b,hb,ey⟩ := choose y hy
  rw [c.replace hx hy (sub ha) (sub hb) ex ey]
  exact commutator_mem_commutator ha hb

theorem Central.mono {D : Subgroup G} (sub : D ≤ W) : Central q D :=
  (inf_le_inf_left _ sub).trans (c.trans (centralizer_le (SetLike.coe_subset_coe.mpr sub)))

end BabaiDiameter.Sections
