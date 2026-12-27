import BabaiDiameter.Restriction.Maximum

/-! Pointwise stabilizers in a linear action. -/
set_option autoImplicit false
namespace BabaiDiameter.Restriction
open Module Submodule OrbitSize
variable {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]
  (ρ : H →* (V ≃ₗ[K] V))

def pointwise (U : Submodule K V) : Subgroup H where
  carrier := {g | ∀ v ∈ U, ρ g v = v}
  one_mem' := by intro v _; rw [map_one,one_apply_eq_self]
  mul_mem' := by
    intro g h hg hh v hv
    rw [map_mul,mul_apply_eq_comp,hh v hv,hg v hv]
  inv_mem' := by
    intro g hg v hv
    apply (ρ g).injective
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self,hg v hv]

theorem mem_iff {U : Submodule K V} {g : H} :
    g ∈ pointwise ρ U ↔ ∀ v ∈ U, ρ g v = v := Iff.rfl

theorem anti {U W : Submodule K V} (le : U ≤ W) : pointwise ρ W ≤ pointwise ρ U :=
  fun _ h v hv => h v (le hv)

theorem pointwise_bot : pointwise ρ ⊥ = ⊤ := by
  apply top_unique
  intro g _ v hv
  rw [show v = 0 from hv,map_zero]

theorem pointwise_top (inj : Function.Injective ρ) : pointwise ρ ⊤ = ⊥ := by
  apply bot_unique
  intro g hg
  apply Subgroup.mem_bot.mpr
  apply inj
  rw [map_one]
  exact LinearEquiv.ext fun x => hg x mem_top

theorem pointwise_sup (U W : Submodule K V) :
    pointwise ρ (U ⊔ W) = pointwise ρ U ⊓ pointwise ρ W := by
  refine le_antisymm (le_inf (anti _ le_sup_left) (anti _ le_sup_right)) ?_
  intro g hg v hv
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add,hg.1 u hu,hg.2 w hw]

theorem translated (U : Submodule K V) (a : H) :
    pointwise ρ U = (pointwise ρ (U.map (ρ a).toLinearMap)).comap
      (MulAut.conj a).toMonoidHom := by
  have key (g : H) (v : V) :
      ρ (MulAut.conj a g) (ρ a v) = ρ a (ρ g v) := by
    rw [← mul_apply_eq_comp,← map_mul,MulAut.conj_apply,inv_mul_cancel_right,
      map_mul,mul_apply_eq_comp]
  ext g
  change g ∈ pointwise ρ U ↔ MulAut.conj a g ∈ pointwise ρ _
  constructor
  · rintro hg _ ⟨v,hv,rfl⟩
    exact (key g v).trans (congrArg _ (hg v hv))
  · intro hg v hv
    apply (ρ a).injective
    exact (key g v).symm.trans (hg _ ⟨v,hv,rfl⟩)

end BabaiDiameter.Restriction
