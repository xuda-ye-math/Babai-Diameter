import BabaiDiameter.LowDegree.Cover
import BabaiDiameter.Classification.Families

/-! The derived central quotient of any fixed subgroup inherits the ambient matrix cover. -/
set_option autoImplicit false
namespace BabaiDiameter.Carriers
open TauCeti LowDegree
variable {n : ℕ}

theorem points {K : Type} [Field K] (P : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (s : P →* P) (lo : 0 < n) (hi : n ≤ limit) : Bounded (FixedPointCandidate s) := by
  let U := fixedSubgroup s
  let W := _root_.commutator U
  let σ : W →* Matrix (Fin n) (Fin n) K :=
    (Units.coeHom _).comp (P.subtype.comp (U.subtype.comp W.subtype))
  have inj : Function.Injective σ := Units.val_injective.comp
    (P.subtype_injective.comp (U.subtype_injective.comp W.subtype_injective))
  refine ⟨W,K,Fin n,inferInstance,inferInstance,inferInstance,inferInstance,⟨⟨0,lo⟩⟩,
    QuotientGroup.mk' (Subgroup.center W),σ,?_,QuotientGroup.mk'_surjective _,
    (QuotientGroup.ker_mk' _).le,?_⟩
  · rwa [Fintype.card_fin]
  · rw [σ.ker_eq_bot_iff.mpr inj]
    exact bot_le

end BabaiDiameter.Carriers
