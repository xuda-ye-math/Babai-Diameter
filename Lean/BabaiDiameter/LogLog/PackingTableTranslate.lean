import BabaiDiameter.LogLog.PackingTableData

/-! Conjugation tests and the translated table in its difference subgroup. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real
open scoped ComplexOrder MatrixOrder Classical commutatorElement

namespace Tables

variable {G : Type} [Group G] (V : BallSystem G) (H : Subgroup G) [Fintype H]

omit [Fintype H] in
theorem inside {t : ℕ} (sol : Layers.term H t = ⊥) :
    Layers.term (⊤ : Subgroup H) t = ⊥ := by
  apply Subgroup.map_injective H.subtype_injective
  rw [Layers.top,Layers.inside,sol,Subgroup.map_bot]

theorem translate {a : ℝ} (ap : 0 ≤ a) (E : Finset G) (ne : E.Nonempty)
    (sub : E ⊆ V.sets a) (inside : (Depth.diff E : Set G) ⊆ H) :
    ∃ Y : Finset H, Y.card = E.card ∧ Y.Nonempty ∧
      Y ⊆ ((V.dilate ap).restrict H).sets 2 ∧
      ∀ x ∈ Y, ∀ y ∈ Y, x⁻¹*y ∈ ((V.dilate ap).restrict H).sets 2 := by
  obtain ⟨z,hz⟩ := ne
  let f (u : E) : H := ⟨z⁻¹*u.val, inside
    (Depth.mem_diff.mpr ⟨z,hz,u,u.property,rfl⟩)⟩
  have inj : Function.Injective f := by
    intro u v h
    exact Subtype.ext (mul_left_cancel (congrArg (fun w : H => w.val) h))
  have short (u v : G) (hu : u ∈ E) (hv : v ∈ E) : u⁻¹*v ∈ (V.dilate ap).sets 2 := by
    change u⁻¹*v ∈ V.sets (2*a)
    rw [two_mul]
    exact V.diff ap ap (sub hu) (sub hv)
  let Y := E.attach.image f
  have card : Y.card = E.card := by
    unfold Y
    rw [Finset.card_image_of_injective _ inj,Finset.card_attach]
  refine ⟨Y,card,Finset.card_pos.mp (card.symm ▸ Finset.card_pos.mpr ⟨z,hz⟩),?_,?_⟩
  · intro u hu
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
    exact (V.dilate ap).mem_restrict.mpr (short z x hz x.property)
  intro u hu v hv
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hv
  apply (V.dilate ap).mem_restrict.mpr
  change (z⁻¹*x.val)⁻¹*(z⁻¹*y.val) ∈ (V.dilate ap).sets 2
  rw [show (z⁻¹*x.val)⁻¹*(z⁻¹*y.val) = x.val⁻¹*y.val by group]
  exact short x y x.property y.property

theorem chains {A : Set G} {m : ℕ} {r : ℝ} (short : ShortChains A m)
    (sub : ∀ g ∈ (V.restrict H).sets r, g.val ∈ A) :
    ShortChains ((V.restrict H).sets r:Set H) m := by
  rintro ⟨a,b,mem,bad,comm⟩
  apply short
  refine ⟨H.subtype ∘ a,H.subtype ∘ b,fun i =>
    ⟨sub _ (mem i).1,sub _ (mem i).2⟩,?_,?_⟩
  · intro i h
    exact bad i (show Commute _ _ from Subtype.ext h.eq)
  · intro i j hij
    exact (comm i j hij).map H.subtype

end Tables
end BabaiDiameter.LogLog.Packing
