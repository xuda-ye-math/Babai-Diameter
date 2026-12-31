import BabaiDiameter.LogLog.FrozenMinimal

/-! A fixed point for the commuting action when all differences are short. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Finset Frozen
open scoped Classical

theorem short_subgroup {M I Ω : Type} [AddCommGroup M] [Finite M] [Nontrivial M]
    [Fintype I] [DecidableEq I] [Fintype Ω] {Z : ℕ} (large : 10^10 ≤ Z)
    (a : FreeGroup I → M →+ M) (act : ∀ x u v, a (u*v) x = a v (a u x))
    (one : ∀ x, a 1 x = x) (comm : ∀ u v x, a u (a v x) = a v (a u x))
    (B : Ω → Type) [∀ i, CommGroup (B i)] [∀ i, Finite (B i)]
    (β : ∀ i, FreeGroup I →* B i) (_onto : ∀ i, Function.Surjective (β i))
    (ble : ∀ i, Nat.card (B i) ^ 100 ≤ Z) (μ : Ω → ℝ) (nonneg : ∀ i, 0 ≤ μ i)
    (mass : ∀ i, ∑ j ∈ univ.filter
      (fun j => ¬ Function.Surjective (fun u : FreeGroup I => (β i u, β j u))), μ j ≤ 1 / 32)
    (diff : ∀ x, ∀ bad : Finset Ω, (∑ i ∈ bad, μ i) ≤ 1/32 →
      (∀ i, i ∉ bad → ∃ (u : FreeGroup I) (y : M),
        u.toWord.length ≤ Z^3 ∧ β i u = 1 ∧ a u y - y = x) → x = 0) :
    ∃ z : M, z ≠ 0 ∧ ∀ u, a u z = z := by
  obtain ⟨z,nz,express⟩ := minimal a comm
  refine ⟨z,nz,fixed act one ?_⟩
  intro t
  by_contra moves
  let good (i : Ω) := ∃ u : FreeGroup I, u.norm ≤ Z^3 ∧ β i u = 1 ∧ a u z ≠ z
  have join (i j : Ω) (pair : Function.Surjective (fun u : FreeGroup I => (β i u,β j u))) :
      good i ∨ good j := by
    obtain ⟨u,len,left,right⟩ := pair_word (β i) (β j) (ble i) (ble j) pair (FreeGroup.of t)
    have wide : Z^2 + 1 ≤ Z^3 := by
      rw [pow_succ Z 2]
      have pos : 0 < Z := by omega
      exact (show Z^2 + 1 ≤ Z^2*2 by
        have := Nat.one_le_pow 2 Z pos
        omega).trans (Nat.mul_le_mul_left _ (by omega))
    rcases move_pair act one (u:=u) moves with first | second
    · exact .inl ⟨u,by omega,left,first⟩
    · refine .inr ⟨u⁻¹ * FreeGroup.of t,?_,?_,second⟩
      · apply (FreeGroup.norm_mul_le _ _).trans
        rw [FreeGroup.norm_inv_eq,FreeGroup.norm_of]
        exact (Nat.add_le_add_right len _).trans wide
      · rw [map_mul,map_inv,right,inv_mul_cancel]
  let bad := univ.filter (fun i => ¬ good i)
  have mem (i : Ω) : i ∈ bad ↔ ¬ good i := by simp [bad]
  apply nz
  apply diff z bad
  · by_cases h : bad.Nonempty
    · obtain ⟨i,hi⟩ := h
      apply le_trans _ (mass i)
      apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => nonneg j)
      intro j hj
      exact mem_filter.mpr ⟨mem_univ j,fun pair =>
        (join i j pair).elim ((mem i).mp hi) ((mem j).mp hj)⟩
    · rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
      norm_num
  · intro i hi
    obtain ⟨u,len,val,ne⟩ := (show good i by by_contra no; exact hi ((mem i).mpr no))
    obtain ⟨y,e⟩ := express u ne
    exact ⟨u,y,len,val,e⟩

end BabaiDiameter.LogLog
