import BabaiDiameter.Mixing.Action
import BabaiDiameter.Linear.Cover

/-! Selecting at most dimension squared many lifted letters that retain irreducibility. -/
set_option autoImplicit false
namespace BabaiDiameter.Mixing
open Module Submodule Vtlean.NonVN
variable {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

open OrbitSize Natural Finset
variable [FiniteDimensional K V] (ρ : H →* (V ≃ₗ[K] V))

theorem symmetric {g : H} {W : Submodule K V} (le : act ρ g W ≤ W) :
    act ρ g⁻¹ W ≤ W := by
  have eq : act ρ g W = W :=
    Submodule.eq_of_le_of_finrank_le le (LinearEquiv.finrank_map_eq (ρ g) W).ge
  rw [← eq,← act_mul,inv_mul_cancel,act_one,eq]

theorem stable_on (irr : Irreducible ρ) {S : Set H} (gen : Subgroup.closure S = ⊤)
    {W : Submodule K V} (sub : ∀ g ∈ S, act ρ g W ≤ W) : W = ⊥ ∨ W = ⊤ := by
  apply Restriction.stable irr
  intro g
  have mem : g ∈ Subgroup.closure S := by rw [gen]; exact Subgroup.mem_top _
  change act ρ g W ≤ W
  induction mem using Subgroup.closure_induction with
  | mem x hx => exact sub x hx
  | one => exact (act_one _ _).le
  | mul x y _ _ a b =>
    rw [act_mul]
    exact le_trans (Submodule.map_mono b) a
  | inv x _ a => exact symmetric _ a

theorem letters (irr : Irreducible ρ) {S : Set H} (gen : Subgroup.closure S = ⊤)
    (one : 1 ∈ S) : ∃ A : Finset H, 1 ∈ A ∧ (A : Set H) ⊆ S ∧
    A.card ≤ (finrank K V)^2+1 ∧ ∀ W, W ≠ ⊥ → W ≠ ⊤ → ∃ t ∈ A, ¬ act ρ t⁻¹ W ≤ W := by
  classical
  let f := fun x : S => (ρ x.val).toLinearMap
  obtain ⟨m,hm,e,eq⟩ := spanning (K:=K) f
  rw [Module.finrank_linearMap K K V V,← pow_two] at hm
  let B := univ.image fun i => (e i).val
  refine ⟨insert 1 B,mem_insert_self _ _,?_,?_,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | hb
    · exact one
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      exact (e i).property
  · have le : B.card ≤ m := card_image_le.trans_eq (by simp)
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (le.trans hm) _)
  intro W nz nt
  by_contra! no
  apply (stable_on ρ irr gen (W:=W) _).elim nz nt
  intro g hg
  rintro _ ⟨v,hv,rfl⟩
  have mem : f ⟨g,hg⟩ ∈ span K (Set.range (f ∘ e)) := by
    rw [eq]
    exact subset_span (Set.mem_range_self _)
  change f ⟨g,hg⟩ v ∈ W
  generalize f ⟨g,hg⟩ = L at mem ⊢
  induction mem using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨i,rfl⟩ := hl
    have h := symmetric ρ (no (e i).val (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))))
    rw [inv_inv] at h
    exact h ⟨v,hv,rfl⟩
  | zero => exact W.zero_mem
  | add x y _ _ a b => exact W.add_mem a b
  | smul c x _ a => exact W.smul_mem c a


end BabaiDiameter.Mixing
