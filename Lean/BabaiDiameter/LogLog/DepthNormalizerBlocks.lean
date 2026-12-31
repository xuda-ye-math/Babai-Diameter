import BabaiDiameter.LogLog.DepthNormalizerImage

/-! The orbit of a point and the permutation action on all orbits. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Depth.Normalizer
open Subgroup Equiv
variable {J : Type} {L : Subgroup (Perm J)} {y z : J}

def block (L : Subgroup (Perm J)) (y : J) : Set J := {z | ∃ v ∈ L, v y = z}

theorem refl (L : Subgroup (Perm J)) (y : J) : y ∈ block L y := ⟨1,L.one_mem,rfl⟩

theorem block_eq (h : z ∈ block L y) : block L z = block L y := by
  obtain ⟨v,hv,rfl⟩ := h
  ext u
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w*v,L.mul_mem hw hv,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w*v⁻¹,L.mul_mem hw (L.inv_mem hv),by simp⟩

theorem move_block {g : Perm J} (h : g ∈ normalizer (L:Set (Perm J))) (y : J) :
    g '' block L y = block L (g y) := by
  ext z
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨g*u*g⁻¹,(mem_normalizer_iff.mp h u).mp hu,by simp⟩
  · rintro ⟨u,hu,rfl⟩
    have inL : g⁻¹*u*g ∈ L := (mem_normalizer_iff.mp h _).mpr (by simpa [mul_assoc])
    exact ⟨_,⟨_,inL,rfl⟩,by simp⟩

theorem preserve_block {g : Perm J} (h : g ∈ normalizer (L:Set (Perm J)))
    (atY : g y ∈ block L y) (z : J) : g z ∈ block L y ↔ z ∈ block L y := by
  have eq := (move_block h y).trans (block_eq atY)
  constructor
  · intro hz
    rw [← eq] at hz
    obtain ⟨w,hw,e⟩ := hz
    exact g.injective e ▸ hw
  · intro hz
    rw [← eq]
    exact Set.mem_image_of_mem g hz

abbrev parts (L : Subgroup (Perm J)) := Set.range (block L)

def part (L : Subgroup (Perm J)) : J → parts L := Set.rangeFactorization (block L)

private def onSets : Perm J →* Perm (Set J) where
  toFun g :=
    { toFun := fun A => g '' A
      invFun := fun A => g.symm '' A
      left_inv := by intro A; simp
      right_inv := by intro A; simp }
  map_one' := by
    ext A x
    change x ∈ (1 : Perm J) '' A ↔ x ∈ A
    simp
  map_mul' g h := by
    apply Perm.ext
    intro A
    exact (Set.image_image g h A).symm

private theorem stable (g : normalizer (L : Set (Perm J))) (A : Set J) :
    onSets g.val A ∈ parts L ↔ A ∈ parts L := by
  have one_way (u : normalizer (L : Set (Perm J))) (T : Set J) (h : T ∈ parts L) :
      onSets u.val T ∈ parts L := by
    obtain ⟨y,rfl⟩ := h
    exact ⟨u.val y,(move_block u.property y).symm⟩
  refine ⟨fun h => ?_,one_way g A⟩
  have e := one_way g⁻¹ _ h
  rw [Subgroup.coe_inv,map_inv] at e
  simpa using e

def onParts (L : Subgroup (Perm J)) :
    normalizer (L:Set (Perm J)) →* Perm (parts L) where
  toFun g := (onSets g.val).subtypePerm (stable g)
  map_one' := by
    apply Perm.ext
    intro A
    apply Subtype.ext
    change onSets (1:Perm J) A.val = A.val
    rw [map_one,Perm.one_apply]
  map_mul' g h := by
    apply Perm.ext
    intro A
    apply Subtype.ext
    exact (Set.image_image g.val h.val A.val).symm

theorem apply_part (g : normalizer (L:Set (Perm J))) (y : J) :
    onParts L g (part L y) = part L (g.val y) :=
  Subtype.ext (move_block g.property y)

theorem onParts_trivial (g : normalizer (L:Set (Perm J))) (hg : g.val ∈ L) :
    onParts L g = 1 := by
  apply Perm.ext
  intro A
  obtain ⟨y,rfl⟩ := Set.rangeFactorization_surjective (f := block L) A
  change onParts L g (part L y) = part L y
  rw [apply_part]
  exact Subtype.ext (block_eq (show g.val y ∈ block L y from ⟨g.val,hg,rfl⟩))

end BabaiDiameter.LogLog.Depth.Normalizer
