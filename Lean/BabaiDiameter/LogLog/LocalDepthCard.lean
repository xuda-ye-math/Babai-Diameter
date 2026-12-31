import BabaiDiameter.LogLog.LocalDepthShort
import Mathlib.GroupTheory.Schreier

/-! Order bounds for bounded-exponent sections. In a finite abelian group
the cokernel of a power map has the same order as its kernel. This permits
passage to arbitrary subgroups without choosing generators for them. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.LocalDepth
open Subgroup

variable {A : Type*} [CommGroup A] [Finite A] {L e : ℕ}

private theorem power_index (A : Type*) [CommGroup A] [Finite A] (e : ℕ) :
    Nat.card (A ⧸ (powMonoidHom (α:=A) e).range) =
      Nat.card (powMonoidHom (α:=A) e).ker := by
  let f := powMonoidHom (α:=A) e
  exact Nat.mul_right_cancel (Nat.card_pos (α:=f.range))
    (f.range.card_eq_card_quotient_mul_card_subgroup.symm.trans (card_ker_mul_card_range f).symm)

private theorem torsion_bound (few : Few (⊤ : Subgroup A) L) (he : 0 < e) :
    Nat.card (powMonoidHom (α:=A) e).ker ≤ e ^ L := by
  rw [← power_index]
  let R := (powMonoidHom (α:=A) e).range
  have killed (y : A ⧸ R) : y ^ e = 1 := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective R y
    rw [← map_pow,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
    exact ⟨x,rfl⟩
  have gen := few.map (QuotientGroup.mk' R)
  rw [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective R)] at gen
  obtain ⟨s,hs,eq⟩ := gen
  have r : Group.rank (A ⧸ R) ≤ L := (Group.rank_le eq).trans hs
  exact (Nat.le_of_dvd (pow_pos he _) (card_dvd_exponent_pow_rank' _ killed)).trans
    (Nat.pow_le_pow_right he r)

private theorem power_index_bound (few : Few (⊤ : Subgroup A) L) (he : 0 < e)
    (P : Subgroup A) : Nat.card (P ⧸ (powMonoidHom (α:=P) e).range) ≤ e ^ L := by
  let K := (powMonoidHom (α:=P) e).ker
  let M := (powMonoidHom (α:=A) e).ker
  have inc (x : K) : (x.val.val) ∈ M :=
    MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp x.property))
  let f : K → M := fun x => ⟨x.val.val,inc x⟩
  have inj : Function.Injective f := by
    intro x y eq
    exact Subtype.ext (Subtype.ext (congrArg (fun z : M => z.val) eq))
  rw [power_index]
  exact (Nat.card_le_card_of_injective f inj).trans (torsion_bound few he)

variable {T D : Type*} [Group T] [Finite T] [Group D]

/-- An exponent-e image factoring through a subgroup of an abelian group
with L generators has order at most e^L. -/
theorem abelian_image (few : Few (⊤ : Subgroup A) L) (he : 0 < e)
    (i : T →* A) (f : T →* D) (onto : Function.Surjective f)
    (ker : i.ker ≤ f.ker) (killed : ∀ x : D, x ^ e = 1) :
    Nat.card D ≤ e ^ L := by
  let R := (powMonoidHom (α:=i.range) e).range
  let q := (QuotientGroup.mk' R).comp i.rangeRestrict
  have surj : Function.Surjective q := (QuotientGroup.mk'_surjective R).comp i.rangeRestrict_surjective
  have inc : q.ker ≤ f.ker := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    change (QuotientGroup.mk' R) (i.rangeRestrict x) = 1 at hx
    rw [QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff] at hx
    obtain ⟨z,hz⟩ := hx
    obtain ⟨y,rfl⟩ := i.rangeRestrict_surjective z
    have eq : i y ^ e = i x := congrArg Subtype.val hz
    have h : x * (y^e)⁻¹ ∈ i.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,map_pow,eq,mul_inv_cancel]
    have hy := MonoidHom.mem_ker.mp (ker h)
    rwa [map_mul,map_inv,map_pow,killed,inv_one,mul_one,← MonoidHom.mem_ker] at hy
  refine le_trans ?_ (power_index_bound few he i.range)
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α:=q.ker))
  rw [card_ker_mul_card_of_surjective surj]
  exact (Nat.mul_le_mul_right _ (card_le_of_le inc)).trans_eq (card_ker_mul_card_of_surjective onto)

end BabaiDiameter.LogLog.LocalDepth
