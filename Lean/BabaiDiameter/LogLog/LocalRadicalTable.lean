import BabaiDiameter.LogLog.Radical
import BabaiDiameter.LogLog.LocalVisibleTable

/-! Restrict the short table to lifts of the socle before taking its
generated subgroup. The kernel in this subgroup inherits the given depth. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Real Subgroup Sections Detection Blocks

namespace LocalVisible
open scoped Classical
variable {G F : Type} [Group G] [Group F]
  {V : BallSystem G} {s : ℝ}

theorem socle_table (φ : G →* F)
    (S : Finset G) (sub : S ⊆ V.sets s)
    (short : ∀ x ∈ Socle.soc F, ∃ y ∈ S, φ y = x)
    {m : ℕ} (endAt : Layers.term (Subgroup.closure (S:Set G) ⊓ φ.ker) m = ⊥)
    {P : Type} [Group P] (d : P ≃* Socle.soc F) :
    ∃ (H : Subgroup G) (q : H →* P), Layers.Controlled V s H ∧
      (∀ z, ∃ x : H, x.val ∈ V.sets s ∧ q x = z) ∧ Layers.term q.ker m = ⊥ := by
  let U := S.filter fun x => φ x ∈ Socle.soc F
  let H := Subgroup.closure (U:Set G)
  have soc : H ≤ (Socle.soc F).comap φ :=
    (Subgroup.closure_le _).mpr (fun _ hx => (Finset.mem_filter.mp hx).2)
  let p := (φ.comp H.subtype).codRestrict (Socle.soc F) (fun x => soc x.property)
  let q := d.symm.toMonoidHom.comp p
  have ctl : Layers.Controlled V s H := ⟨(U:Set G),rfl,
    Finset.coe_subset.mpr ((Finset.filter_subset _ _).trans sub)⟩
  refine ⟨H,q,ctl,?_,?_⟩
  · intro z
    obtain ⟨y,hy,eq⟩ := short (d z) (d z).property
    have mem : y ∈ H := Subgroup.subset_closure
      (Finset.mem_filter.mpr ⟨hy,eq.symm ▸ (d z).property⟩)
    refine ⟨⟨y,mem⟩,sub hy,?_⟩
    exact (congrArg d.symm (show p ⟨y,mem⟩ = d z from Subtype.ext eq)).trans
      (d.symm_apply_apply _)
  · have eq : q.ker = φ.ker.subgroupOf H := by
      unfold q
      rw [MonoidHom.ker_comp_of_injective _ _ d.symm.injective]
      ext x
      rw [MonoidHom.mem_ker,mem_subgroupOf,MonoidHom.mem_ker]
      exact ⟨fun a => congrArg Subtype.val a,fun a => Subtype.ext a⟩
    have le : H ≤ Subgroup.closure (S:Set G) :=
      Subgroup.closure_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    rw [eq,← map_eq_bot_iff_of_injective _ H.subtype_injective,Layers.map,
      subgroupOf_map_subtype,inf_comm]
    exact bot_unique ((Layers.mono (inf_le_inf le le_rfl) m).trans endAt.le)

end LocalVisible
end BabaiDiameter.LogLog
