import BabaiDiameter.Sharing.Absorb

/-! Projecting a normal subgroup of a normal subgroup through the soluble kernel. -/
set_option autoImplicit false
namespace BabaiDiameter.Sharing
open Subgroup Sections Real
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H] {T : ι → Type*} [∀ i, Group (T i)]
  {δ : G →* (∀ i, T i)} {A B D : Subgroup G} {i : ι} {S : Set ι}
variable [Finite ι] [∀ i, IsSimpleGroup (T i)]
  [δ.range.Normal] (na : ∀ i, ¬ IsMulCommutative (T i))
include na

theorem range_normal (D : Subgroup G) [D.Normal] : (δ.comp D.subtype).range.Normal := by
  rw [live_id]
  exact normal_image na D

omit [Finite ι] [∀ i, IsSimpleGroup (T i)] [δ.range.Normal] na in
theorem normal_lift (D : Subgroup G) [D.Normal] (K : Subgroup (∀ i, T i)) [K.Normal] :
    ((K.comap (δ.comp D.subtype)).map D.subtype).Normal := by
  have e : (K.comap (δ.comp D.subtype)).map D.subtype = D ⊓ K.comap δ := by
    rw [← Subgroup.comap_comap,Subgroup.map_comap_eq,Subgroup.range_subtype]
  rw [e]
  infer_instance

theorem core_image {m : ℕ} (endAt : Layers.term δ.ker m = ⊥)
    (A D : Subgroup G) [D.Normal] (B : Subgroup D) [B.Normal] (le : B ≤ A.subgroupOf D) :
    B.map (δ.comp D.subtype) ≤ A.normalCore.map δ := by
  let p := δ.comp D.subtype
  have pn : p.range.Normal := range_normal na D
  let K := B.map p
  have kn : K.Normal := normal_image na B
  have := normal_perfect na K
  let U := K.comap p
  have e : U.map p = K := (Subgroup.map_comap_eq p K).trans (inf_eq_right.mpr (B.map_le_range p))
  have t : Layers.term U m ≤ B := absorb (inherited endAt D) e.le
  have un : (U.map D.subtype).Normal := normal_lift (δ:=δ) D K
  have u : Layers.term (U.map D.subtype) m ≤ A.normalCore := by
    apply normal_le_normalCore.mpr
    rw [← Layers.map]
    exact Subgroup.map_le_iff_le_comap.mpr (t.trans le)
  have l := Subgroup.map_mono (f:=δ) u
  rw [← Layers.map,Subgroup.map_map,Layers.map,e,unchanged] at l
  exact l

end BabaiDiameter.Sharing
