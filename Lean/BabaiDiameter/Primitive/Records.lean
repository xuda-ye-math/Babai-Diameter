import BabaiDiameter.Primitive.Core

/-! Recording one coset and one automorphism determines the image in the coset action. -/
set_option autoImplicit false
namespace BabaiDiameter.Primitive
open Real Subgroup Layers Length
open scoped commutatorElement
variable {G : Type*} [Group G] {H D : Subgroup G}

variable [D.Normal] (gen : H ⊔ D = ⊤)
include gen

theorem detected {a : G} (h : a ∈ H)
    (c : ∀ d ∈ D, (↑a : G ⧸ H.normalCore) * ↑d * (↑a)⁻¹ = (↑d : G ⧸ H.normalCore)) :
    a ∈ H.normalCore := by
  apply tested gen h
  intro d hd
  apply H.normalCore_le
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' H.normalCore ⁅a,d⁆ = 1
  rw [map_commutatorElement,commutatorElement_def]
  exact mul_inv_eq_one.mpr (c d hd)

theorem records [Finite G] :
    Nat.card (G ⧸ H.normalCore) ≤ H.index *
      Nat.card (MulAut (D.map (QuotientGroup.mk' H.normalCore))) := by
  classical
  let p := QuotientGroup.mk' H.normalCore
  let A := D.map p
  have n : A.Normal := Normal.map ‹D.Normal› p (QuotientGroup.mk'_surjective _)
  let f : G ⧸ H.normalCore →* MulAut A := MulAut.conjNormal
  choose r hr using QuotientGroup.mk'_surjective H.normalCore
  rw [index_eq_card,← Nat.card_prod]
  apply Nat.card_le_card_of_injective (fun x => ((r x : G ⧸ H), f x))
  intro x y eq
  obtain ⟨xy,e⟩ := Prod.mk.inj eq
  have k : f (x⁻¹*y) = 1 := by rw [map_mul,map_inv,e,inv_mul_cancel]
  have h : (r x)⁻¹*r y ∈ H.normalCore := by
    refine detected gen (QuotientGroup.eq.mp xy) ?_
    intro d hd
    let w : A := ⟨p d,⟨d,hd,rfl⟩⟩
    have t := congrArg (fun u : MulAut A => (u w).val) k
    change p ((r x)⁻¹*r y) * p d * (p ((r x)⁻¹*r y))⁻¹ = p d
    have r' (a) : p (r a) = a := hr a
    rw [map_mul,map_inv,r',r']
    exact t
  exact (hr x).symm.trans ((QuotientGroup.eq.mpr h).trans (hr y))


end BabaiDiameter.Primitive
