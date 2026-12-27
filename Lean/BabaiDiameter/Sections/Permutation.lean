import BabaiDiameter.Sections.Stabilizer
import BabaiDiameter.Sections.Degree

/-! Permutation quotients give faithful complex representations of simple groups. -/
set_option autoImplicit false
namespace BabaiDiameter.Sections
open Subgroup Real
open scoped commutatorElement
variable {G H I : Type*} [Group G] [Group H]

open MulAction
variable [Finite G] [IsSimpleGroup G]

theorem of_index (A : Subgroup G) (nt : A ≠ ⊤) : Degree G A.index := by
  classical
  let : Fintype (G ⧸ A) := Fintype.ofFinite _
  let ρ := UnitaryRep.ofMulAction G (G ⧸ A)
  let f : G →* Matrix (G ⧸ A) (G ⧸ A) ℂ := MonoidHom.ofClass ρ
  have inj : Function.Injective f := by
    apply f.ker_eq_bot_iff.mp
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker with h | h
    · exact h
    exfalso
    apply nt
    apply top_unique
    intro x _
    rw [← stabilizer_quotient A,mem_stabilizer_iff]
    let i : G ⧸ A := ↑(1:G)
    have e : ρ x = 1 := MonoidHom.mem_ker.mp
      (show x ∈ f.ker from h.symm ▸ Subgroup.mem_top x)
    have k : ρ x i i = 1 := by rw [e,Matrix.one_apply_eq]
    rw [show ρ = UnitaryRep.ofMulAction G (G ⧸ A) from rfl,
      UnitaryRep.ofMulAction_apply] at k
    by_contra ne
    rw [ite_eq_right (Ne.symm ne)] at k
    exact zero_ne_one k
  let b := Matrix.reindexRingEquiv ℂ (Fintype.equivFin (G ⧸ A))
  exact ⟨_,Fintype.card_pos,by rw [index_eq_card,Nat.card_eq_fintype_card],
    b.toMonoidHom.comp f,b.injective.comp inj⟩

theorem of_permutation (I : Type*) [Finite I] [Finite H] [MulAction H I] [FaithfulSMul H I]
    (q : H →* G) (onto : Function.Surjective q) : Degree G (Nat.card I) := by
  obtain ⟨A,nt,le⟩ := permutation_quotient I q onto
  exact (of_index A nt).mono le

end BabaiDiameter.Sections
