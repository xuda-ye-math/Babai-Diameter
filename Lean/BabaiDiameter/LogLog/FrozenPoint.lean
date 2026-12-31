import BabaiDiameter.LogLog.FrozenPlateau
import BabaiDiameter.LogLog.FrozenSubgroup

/-! Point orbits and their stabilizers for a finite permutation image. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Frozen

variable {L I : Type} [Group L] {p : L →* Equiv.Perm I} {H K : Subgroup L} {i j : I}

def Bad (p : L →* Equiv.Perm I) (H : Subgroup L) (i j : I) : Prop :=
  ¬ ∀ g ∈ H, ∀ h ∈ H, ∃ k ∈ H, p k i = p g i ∧ p k j = p h j

def points (p : L →* Equiv.Perm I) (H : Subgroup L) (i : I) : Set I :=
  {j | ∃ g ∈ H, p g i = j}

def pointStab (p : L →* Equiv.Perm I) (H : Subgroup L) (i : I) : Subgroup H :=
  let _ : MulAction H I := MulAction.compHom I (p.comp H.subtype)
  MulAction.stabilizer H i

theorem point_index (p : L →* Equiv.Perm I) (H : Subgroup L) (i : I) :
    (pointStab p H i).index = (points p H i).ncard := by
  let _ : MulAction H I := MulAction.compHom I (p.comp H.subtype)
  change (MulAction.stabilizer H i).index = _
  rw [MulAction.index_stabilizer]
  congr 1
  ext j
  rw [MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g,e⟩ => ⟨g,g.property,e⟩,fun ⟨g,hg,e⟩ => ⟨⟨g,hg⟩,e⟩⟩

theorem point_stab_eq (g h : H) :
    g⁻¹*h ∈ pointStab p H i ↔ p g.val i = p h.val i := by
  change p (g.val⁻¹*h.val) i = i ↔ _
  rw [map_mul,map_inv,Equiv.Perm.mul_apply,Equiv.Perm.inv_eq_iff_eq,eq_comm]

theorem points_mono (le : K ≤ H) : points p K i ⊆ points p H i := by
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨g,le hg,rfl⟩

theorem points_pos [Finite I] (p : L →* Equiv.Perm I) (H : Subgroup L) (i : I) :
    0 < (points p H i).ncard :=
  (Set.ncard_pos (Set.toFinite _)).mpr ⟨i,1,H.one_mem,by simp⟩

theorem points_limit [Fintype I] (p : L →* Equiv.Perm I) (H : Subgroup L) (i : I) :
    (points p H i).ncard ≤ Fintype.card I := by
  rw [← Nat.card_eq_fintype_card]
  exact Set.ncard_le_card _

theorem insufficient (bad : Bad p H i j) (le : K ≤ H)
    (fix : ∀ g ∈ K, p g i = i) : ∃ h ∈ H, p h j ∉ points p K j := by
  by_contra! all
  apply bad
  intro g hg t ht
  obtain ⟨k,hk,e⟩ := all (g⁻¹*t) (H.mul_mem (H.inv_mem hg) ht)
  refine ⟨g*k,H.mul_mem hg (le hk),?_,?_⟩
  · rw [map_mul,Equiv.Perm.mul_apply,fix k hk]
  · rw [map_mul,Equiv.Perm.mul_apply,e,← Equiv.Perm.mul_apply,← map_mul,
      mul_inv_cancel_left]

end BabaiDiameter.LogLog.Frozen
