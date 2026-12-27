import BabaiDiameter.Socle.Minimal

/-! The socle is characteristic, and minimal normal subgroups are characteristically simple. -/
set_option autoImplicit false
namespace BabaiDiameter.Socle
open Subgroup
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {A B D N : Subgroup G}

theorem map_ne {f : G →* H} (inj : Function.Injective f) (n : A ≠ ⊥) : A.map f ≠ ⊥ := by
  intro h
  exact n (map_injective inj (h.trans (Subgroup.map_bot _).symm))

theorem transport (a : Layers.Minimal A) (f : G ≃* H) :
    Layers.Minimal (A.map f.toMonoidHom) := by
  refine ⟨a.normal.map _ f.surjective,map_ne f.injective a.nonzero,?_⟩
  intro B n l h
  apply map_le_iff_le_comap.mpr
  apply a.minimal _ (n.comap _)
  · exact (comap_mono l).trans (comap_map_eq_self_of_injective f.injective A).le
  · intro e
    apply h
    rw [← map_comap_eq_self_of_surjective (f:=f.toMonoidHom) f.surjective B,e,Subgroup.map_bot]

instance characteristic : (soc G).Characteristic := by
  refine characteristic_iff_le_comap.mpr (fun f => test ?_)
  intro A a
  exact map_le_iff_le_comap.mp (contained (transport a f))

theorem char_normal [A.Normal] (N : Subgroup A) [N.Characteristic] :
    (N.map A.subtype).Normal := by
  constructor
  rintro _ ⟨x,hx,rfl⟩ g
  let f : MulAut A := MulAut.conjNormal g
  have e := characteristic_iff_le_comap.mp (inferInstance : N.Characteristic) f hx
  exact ⟨f x,e,rfl⟩

theorem simple_char (a : Layers.Minimal A) (N : Subgroup A) [N.Characteristic] (nz : N ≠ ⊥) :
    N = ⊤ := by
  have n := a.normal
  have t := a.minimal _ (char_normal N) (map_subtype_le _) (map_ne A.subtype_injective nz)
  apply map_injective A.subtype_injective
  rw [Subgroup.map_top,range_subtype]
  exact (map_subtype_le _).antisymm t

theorem generated [Finite G] (a : Layers.Minimal A) : soc A = ⊤ := by
  have := A.nontrivial_iff_ne_bot.mpr a.nonzero
  exact simple_char a _ nonzero

theorem center (a : Layers.Minimal A) (na : ¬ IsMulCommutative A) : Subgroup.center A = ⊥ := by
  by_contra ne
  exact na (center_eq_top_iff.mp (simple_char a _ ne))

end BabaiDiameter.Socle
