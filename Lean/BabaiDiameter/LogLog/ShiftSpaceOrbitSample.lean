import BabaiDiameter.LogLog.ShiftSpaceOrbitWords
import BabaiDiameter.LogLog.ShiftSpaceOrbitExceptional

/-! A simultaneous test set for characters, obtained by counting the missed samples. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Orbit
open Finset

variable {J : Type} [Fintype J]

theorem avoid {U W : Type} [Fintype U] [Fintype W] [Nonempty U]
    (big : Fintype.card J < Fintype.card W) (P : J → U → Prop)
    (few : ∀ i, ∃ f : {x // P i x} × W → U, Function.Injective f) :
    ∃ x : U, ∀ i, ¬ P i x := by
  classical
  by_contra! bad
  let T (i : J) := {x // P i x}
  let a : (Σ i, T i) → U := fun s => s.2.val
  have onto : Function.Surjective a := by
    intro x
    obtain ⟨i, hi⟩ := bad x
    exact ⟨⟨i, x, hi⟩, rfl⟩
  have le := Fintype.card_le_of_surjective a onto
  rw [Fintype.card_sigma] at le
  have bound (i : J) (_ : i ∈ univ) : Fintype.card (T i) * Fintype.card W ≤ Fintype.card U := by
    obtain ⟨f, hf⟩ := few i
    rw [← Fintype.card_prod]
    exact Fintype.card_le_of_injective f hf
  have s := sum_le_sum bound
  rw [← sum_mul, sum_const, card_univ, smul_eq_mul, mul_comm (Fintype.card J)] at s
  exact (Nat.mul_lt_mul_of_pos_left big (Fintype.card_pos (α := U))).not_ge
    ((Nat.mul_le_mul_right _ le).trans s)

variable {G : Type} [Group G] {p l : ℕ}

theorem recover (hp : p.Prime) (v : J → G) (ψ : G →* ℂ) (i : J)
    (order : ψ (v i) ^ p = 1) (ne : ψ (v i) ≠ 1) (a b : J → Fin p)
    (ha : ψ (word v (fun j => (a j).val)) = 1)
    (hb : ψ (word v (fun j => (b j).val)) = 1)
    (agree : ∀ j, j ≠ i → a j = b j) : a = b := by
  classical
  funext j
  by_cases h : j = i
  · subst j
    apply Fin.ext
    apply (primitive hp order ne).pow_inj (a i).isLt (b i).isLt
    rw [map_word, ← prod_erase_mul _ _ (mem_univ i)] at ha hb
    have eq : (∏ j ∈ univ.erase i, ψ (v j) ^ (a j).val) =
        ∏ j ∈ univ.erase i, ψ (v j) ^ (b j).val :=
      prod_congr rfl fun j hj => by rw [agree j (mem_erase.mp hj).1]
    rw [← eq] at hb
    exact mul_left_cancel₀ (left_ne_zero_of_mul (ha.trans_ne one_ne_zero)) (ha.trans hb.symm)
  exact agree j h

theorem sample (hp : p.Prime) (big : Fintype.card J < p ^ l)
    (ψ : J → G →* ℂ) (law : ∀ i g, ψ i g ^ p = 1) (χ : G →* ℂ) :
    ∃ w : Fin l → G, (∀ k, χ (w k) = 1) ∧
      ∀ i, (∃ g, χ g = 1 ∧ ψ i g ≠ 1) → ∃ k, ψ i (w k) ≠ 1 := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have pick (i : J) : ∃ v : G, χ v = 1 ∧
      ((∃ g, χ g = 1 ∧ ψ i g ≠ 1) → ψ i v ≠ 1) := by
    by_cases h : ∃ g, χ g = 1 ∧ ψ i g ≠ 1
    · obtain ⟨g, hg, ne⟩ := h
      exact ⟨g, hg, fun _ => ne⟩
    exact ⟨1, map_one χ, fun t => (h t).elim⟩
  choose v hv he using pick
  let U := Fin l → J → Fin p
  let W := Fin l → Fin p
  let w (x : U) (k : Fin l) := word v (fun j => (x k j).val)
  let P (i : J) (x : U) := ψ i (v i) ≠ 1 ∧ ∀ k, ψ i (w x k) = 1
  have few (i : J) : ∃ f : {x // P i x} × W → U, Function.Injective f := by
    let f : {x // P i x} × W → U := fun a k => Function.update (a.1.val k) i (a.2 k)
    refine ⟨f, fun a b e => Prod.ext (Subtype.ext ?_) ?_⟩
    · funext k
      apply recover hp v (ψ i) i (law _ _) a.1.property.1 _ _ (a.1.property.2 k) (b.1.property.2 k)
      intro j hj
      have t := congrFun (congrFun e k) j
      simpa only [f, Function.update_of_ne hj] using t
    · funext k
      simpa only [f, Function.update_self] using congrFun (congrFun e k) i
  have enough : Fintype.card J < Fintype.card W := by
    simpa only [W, Fintype.card_fun, Fintype.card_fin] using big
  obtain ⟨x, hx⟩ := avoid enough P few
  refine ⟨w x, fun k => ?_, fun i hi => ?_⟩
  · simp only [w, map_word, hv, one_pow, prod_const_one]
  · by_contra! miss
    exact hx i ⟨he i hi, miss⟩

end BabaiDiameter.LogLog.Orbit
