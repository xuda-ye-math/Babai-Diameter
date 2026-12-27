import BabaiDiameter.Bounds.Alternating
import BabaiDiameter.Sections.Perfect

/-! Independent simple factors on disjoint sets of five letters. -/
set_option autoImplicit false
namespace BabaiDiameter.Packing
open Subgroup Real
variable {G H ι : Type*} [Group G] [Group H] {n m d : ℕ}
  {T : ι → Type*} [∀ i, Group (T i)] {f : G →* (∀ i, T i)}
  {F : BallSystem G} {s Y X k b C : ℝ}

abbrev Five := alternatingGroup (Fin 5)

theorem simple : IsSimpleGroup Five := alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])

theorem nonabelian : ¬ IsMulCommutative Five := by
  intro a
  have c : (Nat.card Five).Prime := Group.is_simple_iff_prime_card.mp simple
  have e := alternating_order (n:=5) le_rfl (MulEquiv.refl Five)
  rw [show Nat.factorial 5 = 120 by decide] at e
  have u : Nat.card Five = 60 := by omega
  rw [u] at c
  exact (by decide : ¬ Nat.Prime 60) c

def action (ι : Type*) : (ι → Five) →* Equiv.Perm (ι × Fin 5) where
  toFun u := {
    toFun := fun v => (v.1,(u v.1).val v.2)
    invFun := fun v => (v.1,(u v.1).val.symm v.2)
    left_inv := fun _ => Prod.ext rfl (Equiv.symm_apply_apply _ _)
    right_inv := fun _ => Prod.ext rfl (Equiv.apply_symm_apply _ _) }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem action_inj : Function.Injective (action ι) := by
  intro x y e
  funext i
  apply Subtype.ext
  apply Equiv.ext
  intro j
  exact congrArg Prod.snd (Equiv.congr_fun e (i,j))

theorem sign [Group.IsPerfect G] (a : G →* Equiv.Perm (Fin n)) (x : G) :
    a x ∈ alternatingGroup (Fin n) := by
  let h := Equiv.Perm.sign.comp a
  have := Group.IsPerfect.range h
  have : Subsingleton h.range := Group.IsPerfect.subsingleton_of_isMulCommutative
  exact congrArg h.range.subtype (Subsingleton.elim (h.rangeRestrict x) 1)

theorem embed [Fintype ι] (le : Fintype.card ι * 5 ≤ n) :
    ∃ a : (ι → Five) →* alternatingGroup (Fin n), Function.Injective a := by
  have c : Fintype.card (ι × Fin 5) ≤ Fintype.card (Fin n) := by
    rwa [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le c
  have : IsSimpleGroup Five := simple
  have := Sections.product_perfect (T:=fun _ : ι => Five) (fun _ => nonabelian)
  let h := (Equiv.Perm.viaEmbeddingHom i).comp (action ι)
  exact ⟨h.codRestrict _ (sign h),fun _ _ eq => action_inj
    (Equiv.Perm.viaEmbeddingHom_injective i (congrArg (alternatingGroup (Fin n)).subtype eq))⟩

end BabaiDiameter.Packing
