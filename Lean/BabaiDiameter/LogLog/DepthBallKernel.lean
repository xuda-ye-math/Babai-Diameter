import BabaiDiameter.LogLog.DepthNormalizer
import BabaiDiameter.LogLog.DepthTrajectory
import BabaiDiameter.LogLog.DepthCode

/-! At level h the relevant kernel fixes every fine part inside the
coarser block of the distinguished point. Only membership and closure
under a commutator with level h-a are needed. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth.Ball
open Equiv Subgroup Normalizer
open scoped commutatorElement
variable {J : Type} {Φ : Subgroup (Perm J)} {a h : ℕ} {y z : J} {u v : Perm J}

def AtLevel (Φ : Subgroup (Perm J)) (a : ℕ) (y : J) (h : ℕ) (u : Perm J) :=
  u ∈ Φ ∧ ∀ z ∈ block (Layers.term Φ (h-a)) y,
    part (Layers.term Φ h) (u z) = part (Layers.term Φ h) z

theorem zero (hu : u ∈ Φ) : AtLevel Φ a y 0 u :=
  ⟨hu,fun z _ => Subtype.ext (block_eq (show u z ∈ block Φ z from ⟨u,hu,rfl⟩))⟩

private theorem same_part {L : Subgroup (Perm J)} {x z : J}
    (e : part L x = part L z) : x ∈ block L z := by
  rw [← show block L x = block L z from congrArg Subtype.val e]
  exact Normalizer.refl L x

theorem AtLevel.point (hu : AtLevel Φ a y h u) :
    u y ∈ block (Layers.term Φ h) y :=
  same_part (hu.2 _ (Normalizer.refl _ _))

theorem AtLevel.end_point (hu : AtLevel Φ a y h u) (done : Layers.term Φ h = ⊥) :
    u y = y := by
  obtain ⟨x,hx,e⟩ := hu.point
  rw [done,mem_bot] at hx
  rw [hx,Perm.one_apply] at e
  exact e.symm

private theorem comm_part {A : Set J} {L : Subgroup (Perm J)}
    (pu : u ∈ keep A) (pv : v ∈ keep A)
    (comm : ∀ z ∈ A, part L (u (v z)) = part L (v (u z))) :
    ∀ z ∈ A, part L (⁅u,v⁆ z) = part L z := by
  intro z hz
  have hv : v⁻¹ z ∈ A := ((keep A).inv_mem pv z).mpr hz
  have hw : u⁻¹ (v⁻¹ z) ∈ A := ((keep A).inv_mem pu _).mpr hv
  simpa [commutatorElement_def] using comm _ hw

theorem AtLevel.branches (hu : AtLevel Φ a y h u) (hv : AtLevel Φ a y (h-a) v) :
    AtLevel Φ a y h ⁅u,v⁆ ∧ AtLevel Φ a y h ⁅v,u⁆ := by
  let L := Layers.term Φ h
  let W := Layers.term Φ (h-a)
  let A := block W y
  have norm : Φ ≤ normalizer (W:Set (Perm J)) := norm_term le_normalizer _
  have pu : u ∈ keep A := by
    obtain ⟨x,hx,e⟩ := hu.point
    have inside : x ∈ W := Layers.decreasing Φ (Nat.sub_le h a) hx
    exact preserve_block (norm hu.1) (show u y ∈ block W y from ⟨x,inside,e⟩)
  have pv : v ∈ keep A := preserve_block (norm hv.1) hv.point
  let g : normalizer (L:Set (Perm J)) := ⟨v,norm_term le_normalizer h hv.1⟩
  have comm (z : J) (hz : z ∈ A) : part L (u (v z)) = part L (v (u z)) := by
    have e := congrArg (onParts L g) (hu.2 z hz)
    rw [apply_part,apply_part] at e
    exact (hu.2 _ ((pv z).mpr hz)).trans e.symm
  exact ⟨⟨Φ.commutator_le_self (commutator_mem_commutator hu.1 hv.1),comm_part pu pv comm⟩,
    ⟨Φ.commutator_le_self (commutator_mem_commutator hv.1 hu.1),comm_part pv pu (fun z hz => (comm z hz).symm)⟩⟩

end BabaiDiameter.LogLog.Depth.Ball
