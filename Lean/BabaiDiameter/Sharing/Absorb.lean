import BabaiDiameter.Sharing.Range

/-! Deep words avoid every normal subgroup quotient invisible on their coordinates. -/
set_option autoImplicit false
namespace BabaiDiameter.Sharing
open Subgroup Sections Real
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H] {T : ι → Type*} [∀ i, Group (T i)]
  {δ : G →* (∀ i, T i)} {A B D : Subgroup G} {i : ι} {S : Set ι}

variable {m : ℕ}

theorem absorb [A.Normal] (endAt : Layers.term δ.ker m = ⊥)
    (le : D.map δ ≤ A.map δ) : Layers.term D m ≤ A := by
  let f := QuotientGroup.mk' A
  have h : D.map f ≤ δ.ker.map f := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,e⟩ := le (show δ x ∈ D.map δ from ⟨x,hx,rfl⟩)
    have a : f y = 1 := (QuotientGroup.eq_one_iff _).mpr hy
    exact ⟨y⁻¹*x,MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,e,inv_mul_cancel]),
      by rw [map_mul,map_inv,a,inv_one,one_mul]⟩
  have k := Layers.mono h m
  rw [← Layers.map,← Layers.map,endAt,Subgroup.map_bot] at k
  have u := bot_unique k
  rw [Subgroup.map_eq_bot_iff] at u
  exact u.trans_eq (QuotientGroup.ker_mk' _)

theorem inherited (endAt : Layers.term δ.ker m = ⊥) (D : Subgroup G) :
    Layers.term (δ.comp D.subtype).ker m = ⊥ := by
  apply Subgroup.map_injective D.subtype_injective
  rw [Layers.map,Subgroup.map_bot]
  apply bot_unique
  apply le_trans _ endAt.le
  apply Layers.mono
  rintro _ ⟨x,hx,rfl⟩
  exact hx

theorem unchanged [Group.IsPerfect A] (m : ℕ) : Layers.term A m = A := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Layers.succ,ih,commutator_eq_self]

end BabaiDiameter.Sharing
