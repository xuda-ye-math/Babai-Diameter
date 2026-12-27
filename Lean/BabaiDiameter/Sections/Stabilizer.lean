import BabaiDiameter.Sections.Simple

/-! A nontrivial quotient of a finite permutation group has a proper subgroup of small index. -/
set_option autoImplicit false
namespace BabaiDiameter.Sections
open Subgroup Real
open scoped commutatorElement
variable {G H I : Type*} [Group G] [Group H]

open MulAction
variable (I) [Finite I] [Finite H] [MulAction H I] [FaithfulSMul H I]
  [Nontrivial G]

theorem permutation_quotient (q : H →* G) (onto : Function.Surjective q) :
    ∃ A : Subgroup G, A ≠ ⊤ ∧ A.index ≤ Nat.card I := by
  let S := {D : Subgroup H | D.map q = ⊤}
  have top : (⊤ : Subgroup H) ∈ S := by
    change (⊤ : Subgroup H).map q = ⊤
    rw [Subgroup.map_top,q.range_eq_top_of_surjective onto]
  obtain ⟨D,hd,minimal⟩ := (Set.toFinite S).exists_minimal ⟨⊤,top⟩
  have range : (q.comp D.subtype).range = ⊤ := by
    rw [MonoidHom.range_comp,Subgroup.range_subtype]
    exact hd
  obtain ⟨z,nz⟩ := exists_ne (1:G)
  obtain ⟨g,hg⟩ : ∃ g : D, (q.comp D.subtype) g = z :=
    show z ∈ (q.comp D.subtype).range from range.symm ▸ Subgroup.mem_top _
  have moved : ∃ i : I, g • i ≠ i := by
    by_contra! fixed
    have e : g = 1 := FaithfulSMul.eq_of_smul_eq_smul (α:=I) fun i =>
      (fixed i).trans (one_smul D i).symm
    exact nz (hg.symm.trans (by rw [e,map_one]))
  obtain ⟨i,hi⟩ := moved
  let B := stabilizer D i
  refine ⟨B.map (q.comp D.subtype),?_,?_⟩
  · intro eq
    have t : B.map D.subtype ∈ S := by
      change (B.map D.subtype).map q = ⊤
      rw [Subgroup.map_map]; exact eq
    obtain ⟨x,hx,k⟩ := minimal t (Subgroup.map_subtype_le B) g.property
    have e : x = g := Subtype.ext k
    exact hi (mem_stabilizer_iff.mp (show g ∈ B from e ▸ hx))
  · rw [index_map,range,index_top,mul_one]
    apply (Subgroup.index_antitone le_sup_left).trans
    rw [show B = stabilizer D i from rfl,index_stabilizer]
    exact Set.ncard_le_card _

end BabaiDiameter.Sections
