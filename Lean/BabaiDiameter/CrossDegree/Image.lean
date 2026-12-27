import BabaiDiameter.CrossDegree.Family

/-! A nontrivial central image suffices in projective quotients. -/
set_option autoImplicit false
namespace BabaiDiameter.CrossDegree
open Module LinearMap
open scoped commutatorElement
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : G →* Module.End ℂ V}

open Subgroup

theorem image [Finite G] {d : ℕ} (h : Sections.Degree G d)
    {Q : Type*} [Group Q] [Finite Q] (ι : Q →* G)
    {Z : Subgroup Q} (ne : Z.map ι ≠ ⊥)
    (full : ∀ x : Q, x ∉ Z → ∀ z ∈ Z, ∃ y : Q, ⁅x,y⁆ = z) :
    Z.index ≤ d^2 := by
  classical
  obtain ⟨g,hg,gn⟩ := (Subgroup.bot_or_exists_ne_one _).resolve_left ne
  let : Nontrivial (Z.map ι) := ⟨⟨⟨g,hg⟩,1,fun e => gn (congrArg Subtype.val e)⟩⟩
  rw [Subgroup.index_eq_card]
  apply family h (Z.map ι).subtype (Z.map ι).subtype_injective (fun i : Q ⧸ Z => ι i.out)
  intro i j ij k
  have hx : i.out⁻¹ * j.out ∉ Z := fun mem =>
    ij ((QuotientGroup.out_eq' i).symm.trans
      ((QuotientGroup.eq.mpr mem).trans (QuotientGroup.out_eq' j)))
  obtain ⟨z,hz,eq⟩ := k.property
  obtain ⟨y,hy⟩ := full _ hx z⁻¹ (Z.inv_mem hz)
  have he : ⁅y,i.out⁻¹ * j.out⁆ = z := by
    rw [← commutatorElement_inv,hy,inv_inv]
  rw [← map_inv,← map_mul,Subgroup.subtype_apply,← eq,← map_mul]
  refine isConj_iff.mpr ⟨ι y,?_⟩
  rw [← map_inv,← map_mul,← map_mul,← he,commutatorElement_def,inv_mul_cancel_right]

end BabaiDiameter.CrossDegree
