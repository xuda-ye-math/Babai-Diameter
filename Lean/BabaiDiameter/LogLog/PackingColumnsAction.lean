import BabaiDiameter.LogLog.PackingColumnsBlocks

/-! Restrict an action to disjoint invariant sets and count the moved sets. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Packing
open Real Subgroup Vtlean.NonVN
open scoped Classical

namespace Clusters
open Finset
variable {G I : Type} [Group G] [DecidableEq I] {C : Finset (Finset I)}

theorem area_size (pair : (C : Set (Finset I)).PairwiseDisjoint id) :
    (∑ S : C, (S.val.card:ℝ)) = ((area C).card:ℝ) := by
  rw [area,card_biUnion pair,Nat.cast_sum]
  exact (sum_subtype C (fun _ => Iff.rfl) (fun S => (S.card:ℝ))).symm

def preserving (p : G →* Equiv.Perm I) (C : Finset (Finset I)) : Subgroup G where
  carrier := {g | ∀ S ∈ C, ∀ i, p g i ∈ S ↔ i ∈ S}
  one_mem' := by
    intro S h i
    rw [map_one,Equiv.Perm.one_apply]
  mul_mem' := by
    intro x y hx hy S hs i
    rw [map_mul,Equiv.Perm.mul_apply,hx S hs,hy S hs]
  inv_mem' := by
    intro x hx S hs i
    rw [map_inv]
    have h := hx S hs ((p x)⁻¹ i)
    rw [← Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply] at h
    exact h.symm

theorem mem_preserving {p : G →* Equiv.Perm I} {g : G}
    (h : ∀ S ∈ C, ∀ i ∈ S, p g i ∈ S) : g ∈ preserving p C := by
  intro S hS i
  refine ⟨fun hi => ?_,h S hS i⟩
  have eq : S.image (p g) = S := eq_of_subset_of_card_le
    (by intro j hj; obtain ⟨z,hz,rfl⟩ := mem_image.mp hj; exact h S hS z hz)
    (card_image_of_injective S (p g).injective).ge
  rw [← eq] at hi
  obtain ⟨j,hj,hji⟩ := mem_image.mp hi
  exact (p g).injective hji ▸ hj

def restrict (p : G →* Equiv.Perm I) (S : C) :
    preserving p C →* Equiv.Perm S.val where
  toFun g := (p g.val).subtypePerm (p := fun i => i ∈ S.val) (g.property S.val S.property)
  map_one' := by
    ext x
    simp
  map_mul' g h := by
    ext x
    simp
    rfl

noncomputable def action (p : G →* Equiv.Perm I) (S : C) :
    preserving p C →* Equiv.Perm (Fin S.val.card) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe S.val)).permCongrHom.toMonoidHom.comp
    (restrict p S)

omit [DecidableEq I] in
theorem action_eq {p : G →* Equiv.Perm I} {S : C} {x y : preserving p C} :
    action p S x = action p S y ↔ ∀ i ∈ S.val, p x.val i = p y.val i := by
  unfold action
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
    EmbeddingLike.apply_eq_iff_eq]
  constructor
  · intro h i hi
    exact congrArg Subtype.val (Equiv.congr_fun h ⟨i,hi⟩)
  · intro h
    exact Equiv.ext fun i => Subtype.ext (h i.val i.property)

theorem moved_count [Fintype I] (p : G →* Equiv.Perm I)
    (pair : (C : Set (Finset I)).PairwiseDisjoint id) (g : preserving p C) :
    (univ.filter fun S : C => action p S g ≠ 1).card ≤
      (univ.filter fun i => p g.val i ≠ i).card := by
  let M := univ.filter fun S : C => action p S g ≠ 1
  have move (S : M) : ∃ i ∈ S.val.val, p g.val i ≠ i := by
    by_contra! h
    apply (mem_filter.mp S.property).2
    rw [← map_one (action p S.val),action_eq]
    intro i hi
    rw [h i hi,Subgroup.coe_one,map_one,Equiv.Perm.one_apply]
  choose f hf hm using move
  let t (S : M) : (univ.filter fun i => p g.val i ≠ i) :=
    ⟨f S,mem_filter.mpr ⟨mem_univ _,hm S⟩⟩
  have inj : Function.Injective t := by
    intro S T h
    have eq : f S = f T := congrArg Subtype.val h
    apply Subtype.ext
    apply Subtype.ext
    by_contra ne
    have d := pair S.val.property T.val.property ne
    exact disjoint_left.mp d (hf S) (eq.symm ▸ hf T)
  have bound := Fintype.card_le_of_injective t inj
  rw [Fintype.card_coe,Fintype.card_coe] at bound
  exact bound

end Clusters
end BabaiDiameter.LogLog.Packing
