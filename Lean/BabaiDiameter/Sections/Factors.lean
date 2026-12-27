import BabaiDiameter.Sections.Tight

/-! Canonical perfect subgroups above perfect factors of a central extension. -/
set_option autoImplicit false
namespace BabaiDiameter.Sections
open Subgroup Real
open scoped commutatorElement
variable {G H I : Type*} [Group G] [Group H]
variable {P : Type*} [Group P] {q : G →* P} {W : Subgroup G}
  {V : BallSystem G} {s r X Y : ℝ}

def above (q : G →* P) (W : Subgroup G) (A : Subgroup P) := W ⊓ A.comap q
def component (q : G →* P) (W : Subgroup G) (A : Subgroup P) :=
  ⁅above q W A,above q W A⁆

variable {A B D : Subgroup P}

theorem preimage (sub : A ≤ W.map q) : (above q W A).map q = A := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr inf_le_right) ?_
  intro a ha
  obtain ⟨w,hw,rfl⟩ := sub ha
  exact ⟨w,⟨hw,ha⟩,rfl⟩

theorem component_le : component q W A ≤ W :=
  (Subgroup.commutator_le_self _).trans inf_le_left

theorem Cover.factor (h : Cover V q D r W) (sub : A ≤ D) [Group.IsPerfect A] :
    Cover V q A r (component q W A) := by
  have eq := preimage (q:=q) (W:=W) (sub.trans h.image.ge)
  have p : Group.IsPerfect ((above q W A).map q) := eq.symm ▸ ‹Group.IsPerfect A›
  refine ⟨?_,(h.central.mono (show above q W A ≤ W from inf_le_left)).tighten p,
    h.central.mono component_le,fun _ hx => h.short _ (component_le hx)⟩
  rw [component,Subgroup.map_commutator,eq,commutator_eq_self]

theorem Central.commute (c : Central q W) (k : ⁅A,B⁆ = ⊥) :
    ⁅component q W A,component q W B⁆ = ⊥ := by
  let E := above q W A
  let F := above q W B
  have le : ⁅E,F⁆ ≤ q.ker := by
    rw [← Subgroup.map_eq_bot_iff,Subgroup.map_commutator]
    exact bot_unique ((commutator_mono
      (Subgroup.map_le_iff_le_comap.mpr (show E ≤ A.comap q from inf_le_right))
      (Subgroup.map_le_iff_le_comap.mpr (show F ≤ B.comap q from inf_le_right))).trans k.le)
  have i : ⁅E,F⁆ ≤ W :=
    (commutator_mono (show E ≤ W from inf_le_left)
      (show F ≤ W from inf_le_left)).trans W.commutator_le_self
  have t : ⁅⁅E,F⁆,E⁆ = ⊥ :=
    commutator_eq_bot_iff_le_centralizer.mpr ((le_inf le i).trans
      ((show q.ker ⊓ W ≤ centralizer (W : Set G) from c).trans
        (centralizer_le (SetLike.coe_subset_coe.mpr inf_le_left))))
  rw [commutator_comm _ E] at t
  exact bot_unique ((commutator_mono le_rfl F.commutator_le_self).trans
    (Layers.double F t.le))

end BabaiDiameter.Sections
