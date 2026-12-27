import BabaiDiameter.TestingRows.Records

/-! Logarithmic costs and translation of the largest fiber of a finite partition. -/
set_option autoImplicit false
namespace BabaiDiameter.Partitions
open Finset
open Real (log log_le_log log_mul log_pow log_nonneg log_le_sub_one_of_pos)
variable {G α β K : Type*} [Group G] {A B : Finset G} {s Y τ U : ℝ}
  {V : BallSystem G} {f : G → α} {P : G → Prop}

open scoped Classical
noncomputable def cost (A : Finset G) (f : G → α) := log (A.image f).card

omit [Group G] in
theorem restrict [Finite β] (p : A.Nonempty) (k : A → β)
    (inj : ∀ x y : A, k x = k y → f x = f y) :
    cost A f ≤ log (Nat.card β) := by
  choose x mem eq using fun a : A.image f => mem_image.mp a.2
  have i : Function.Injective (fun a => k ⟨x a,mem a⟩) := fun a b e =>
    Subtype.ext ((eq a).symm.trans ((inj _ _ e).trans (eq b)))
  have c := Nat.card_le_card_of_injective _ i
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at c
  exact log_le_log (Nat.cast_pos.mpr (card_pos.mpr (p.image f))) (Nat.cast_le.mpr c)

theorem translate (a : A.Nonempty) (f : G → α) :
    ∃ B : Finset G, B.Nonempty ∧ log A.card ≤ cost A f + log B.card ∧
      ∀ z ∈ B, ∃ x ∈ A, ∃ y ∈ A, f x = f y ∧ z = x*y⁻¹ := by
  let t := fun b => A.filter (fun x => f x = b)
  obtain ⟨b,hb,hi⟩ := exists_max_image (A.image f) (fun i => (t i).card) (a.image _)
  obtain ⟨y,q,rfl⟩ := mem_image.mp hb
  have m : (t (f y)).Nonempty := ⟨y,mem_filter.mpr ⟨q,rfl⟩⟩
  let g := fun x : G => x*y⁻¹
  refine ⟨(t (f y)).image g,m.image g,?_,?_⟩
  · rw [cost,card_image_of_injective _ (mul_left_injective _),add_comm,← log_mul
      (Nat.cast_pos.mpr (card_pos.mpr m)).ne' (Nat.cast_pos.mpr (card_pos.mpr (a.image f))).ne']
    apply log_le_log (Nat.cast_pos.mpr (card_pos.mpr a))
    rw [← Nat.cast_mul]
    apply Nat.cast_le.mpr
    apply card_le_mul_card_image
    exact hi
  · intro z hz
    obtain ⟨x,u,rfl⟩ := mem_image.mp hz
    exact ⟨x,(mem_filter.mp u).1,y,q,(mem_filter.mp u).2,rfl⟩

end BabaiDiameter.Partitions
