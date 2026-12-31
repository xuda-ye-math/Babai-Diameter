import BabaiDiameter.LogLog.PackingPermActive
import BabaiDiameter.LogLog.PackingColumns

/-! Translate the selected family and restrict its action to the active coordinates. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Vtlean.NonVN Finset Real
open scoped Classical commutatorElement

namespace Permutations
open Clusters

variable {G I : Type} [Group G] (p : G →* Equiv.Perm I)

abbrev stabilizer (Ω : Finset I) := preserving p {Ω}

def action (Ω : Finset I) : stabilizer p Ω →* Equiv.Perm Ω :=
  Clusters.restrict p (C := {Ω}) ⟨Ω,mem_singleton_self _⟩

theorem action_val {Ω : Finset I} (u : stabilizer p Ω) (i : Ω) :
    (action p Ω u i).val = p u.val i.val := rfl

variable [DecidableEq I] [Fintype I]

private theorem normalized {E : Finset G} {z x : G} (hz : z ∈ E) (hx : x ∈ E) :
    z⁻¹*x ∈ stabilizer p (active p E) := by
  apply mem_preserving
  intro S hS
  obtain rfl := mem_singleton.mp hS
  intro i hi
  by_contra h
  have eq : ∀ j ∉ active p E, p (z⁻¹*x) j = j := by
    intro j hj
    rw [map_mul,map_inv,Equiv.Perm.mul_apply,Equiv.Perm.inv_eq_iff_eq]
    exact inactive p hj hx hz
  have e := (p (z⁻¹*x)).injective (eq _ h)
  exact h (e.symm ▸ hi)

theorem translate {A E : Finset G} (ea : E ⊆ A) (ne : E.Nonempty)
    (pres : Prescribed p E (active p E)) :
    let Ω := active p E
    ∃ U : Finset (stabilizer p Ω), U.Nonempty ∧ (∀ u ∈ U, u.val ∈ ball A 2) ∧
      ∀ T : Finset (stabilizer p Ω), T ⊆ U → T.Nonempty → ∀ S : Finset Ω,
      (∀ x ∈ T, ∀ y ∈ T, ∀ i ∈ S, action p Ω x i = action p Ω y i) →
        log (T.card:ℝ)+10^25*(S.card:ℝ) ≤ log (U.card:ℝ) := by
  intro Ω
  obtain ⟨z,hz⟩ := ne
  let f := fun x : G => if h : z⁻¹*x ∈ stabilizer p Ω then
    (⟨z⁻¹*x,h⟩ : stabilizer p Ω) else 1
  have val (x : G) (hx : x ∈ E) : (f x).val = z⁻¹*x := by
    have keep : z⁻¹*x ∈ stabilizer p Ω := normalized p hz hx
    simp only [f,keep,↓reduceDIte]
  have inj : Set.InjOn f (E:Set G) := by
    intro x hx y hy h
    have e := congrArg Subtype.val h
    rw [val x hx,val y hy] at e
    exact mul_left_cancel e
  refine ⟨E.image f,⟨f z,mem_image_of_mem _ hz⟩,?_,?_⟩
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    rw [val _ hx,show (2:ℝ) = 1+1 by norm_num]
    exact mem_ball_mul zero_le_one zero_le_one
      (mem_ball_inv (subset_ball le_rfl (ea hz))) (subset_ball le_rfl (ea hx))
  · intro T sub tn S same
    let C := E.filter (fun x => f x ∈ T)
    have ce : C ⊆ E := filter_subset _ _
    have cover : C.image f = T := by
      ext u
      constructor
      · intro hu
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
        exact (mem_filter.mp hx).2
      · intro hu
        obtain ⟨x,hx,rfl⟩ := mem_image.mp (sub hu)
        exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hu⟩)
    have cn : C.Nonempty := Finset.Nonempty.of_image (f := f) (cover.symm ▸ tn)
    have inc : S.image Subtype.val ⊆ Ω := image_subset_iff.mpr (fun i _ => i.property)
    have agree : ∀ x ∈ C, ∀ y ∈ C, ∀ i ∈ S.image Subtype.val, p x i = p y i := by
      intro x hx y hy i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have e := congrArg Subtype.val (same (f x) (mem_filter.mp hx).2
        (f y) (mem_filter.mp hy).2 j hj)
      rw [action_val,action_val,val x (ce hx),val y (ce hy),map_mul,map_mul,
        Equiv.Perm.mul_apply,Equiv.Perm.mul_apply] at e
      exact (p z⁻¹).injective e
    have gain := pres C ce cn _ inc agree
    rw [card_image_of_injective _ Subtype.val_injective] at gain
    rw [← cover,card_image_of_injOn (inj.mono (coe_subset.mpr ce)),card_image_of_injOn inj]
    exact gain

end Permutations

end BabaiDiameter.LogLog.Packing
