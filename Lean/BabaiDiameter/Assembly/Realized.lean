import BabaiDiameter.ClassSize.Cover
import BabaiDiameter.Classification.Families

/-! Existence of a dense natural action is independent of the chosen carrier. -/
set_option autoImplicit false
namespace BabaiDiameter.Assembly
open Natural TauCeti
open Real (log)
universe u

def Realized (G : Type u) [Group G] [Fintype G] : Prop :=
  ∃ (H K W : Type) (_ : Group H) (_ : Field K) (_ : Fintype K) (_ : AddCommGroup W)
    (_ : Module K W) (_ : FiniteDimensional K W) (π : H →* G) (ρ : H →* (W ≃ₗ[K] W)),
    DenseCover π ρ

theorem Realized.transfer {G G' : Type*} [Group G] [Fintype G] [Group G'] [Fintype G']
    (e : G ≃* G') (h : Realized G) : Realized G' := by
  obtain ⟨H,K,W,gh,fk,tk,aw,mw,fd,π,ρ,a⟩ := h
  refine ⟨H,K,W,gh,fk,tk,aw,mw,fd,e.toMonoidHom.comp π,ρ,
    ⟨⟨e.surjective.comp a.onto,?_,a.injective,a.irreducible,a.high,?_,?_⟩,?_⟩⟩
  · rw [← a.center]
    ext x
    simp only [MonoidHom.mem_ker,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
      EmbeddingLike.map_eq_one_iff]
  · rw [← Fintype.card_congr e.toEquiv]
    exact a.order
  · obtain ⟨t,ne,r⟩ := a.root
    exact ⟨t,fun eq => ne (e.injective (eq.trans (map_one e).symm)),r⟩
  · rw [← Nat.card_congr e.toEquiv]
    exact a.dense

end BabaiDiameter.Assembly
