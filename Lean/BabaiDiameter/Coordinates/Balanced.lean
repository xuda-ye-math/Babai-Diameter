import BabaiDiameter.Coordinates.Inner

/-! Balanced combination of finitely many conditions with an eightfold cost at each level. -/
set_option autoImplicit false
namespace BabaiDiameter.Coordinates
open Subgroup Finset
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H P ι : Type*} [Group G] [Group H] [Group P]
  {q : H →* MulAut P} {f : P →* G} {a b : H} {x y : G} {v u : P}
  {V : BallSystem H} {s t r X : ℝ}

variable {T : ι → Type*} [∀ i, Group (T i)] {i j : ι}
  {δ : H →* MulAut (∀ i, T i)} {w : ∀ i, T i}
variable [Finite ι] [∀ i, Finite (T i)]

omit [Finite ι] in
theorem split [DecidableEq ι] (A : Finset ι) (k : ℕ) (p : A.card ≤ 2*k) :
    ∃ B C : Finset ι, B ∪ C = A ∧ B.card ≤ k ∧ C.card ≤ k := by
  obtain ⟨B,b,e⟩ := exists_subset_card_eq (min_le_left A.card k)
  exact ⟨B,A \ B,union_sdiff_of_subset b,e.le.trans (min_le_right _ _),
    by rw [card_sdiff_of_subset b,e]; omega⟩

omit [Finite ι] in
theorem balanced [DecidableEq ι] {F : Finset ι → ℝ → Prop}
    (start : ∀ A : Finset ι, A.card ≤ 1 → F A s)
    (join : ∀ B C t, s ≤ t → F B t → F C t → F (B ∪ C) (8*t))
    (sn : 0 ≤ s) {A : Finset ι} {k : ℕ} (p : A.card ≤ 2^k) :
    F A (8^k*s) := by
  induction k generalizing A with
  | zero => simpa only [pow_zero,one_mul] using start A p
  | succ k ih =>
    rw [pow_succ'] at p ⊢
    obtain ⟨B,C,rfl,b,c⟩ := split _ _ p
    rw [mul_assoc]
    exact join _ _ _ (le_mul_of_one_le_left sn (one_le_pow₀ (by norm_num))) (ih b) (ih c)

omit [Finite ι] in
theorem all_indices [DecidableEq ι] [Fintype ι] {F : Finset ι → ℝ → Prop}
    (start : ∀ A : Finset ι, A.card ≤ 1 → F A s)
    (join : ∀ B C t, s ≤ t → F B t → F C t → F (B ∪ C) (8*t))
    (sn : 0 ≤ s) (big : 1 ≤ X) (size : (Nat.card ι:ℝ) ≤ 2*X) :
    ∃ t, t ≤ 64*X^3*s ∧ F univ t := by
  let n := Nat.card ι
  let k := (Nat.log 2 n).succ
  have p : (univ : Finset ι).card ≤ 2^k := by
    rw [card_univ,← Nat.card_eq_fintype_card]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  refine ⟨_,?_,balanced start join sn p⟩
  have t : (2:ℝ)^(Nat.log 2 n) ≤ 2*X := by
    by_cases a : n = 0
    · rw [a,show Nat.log 2 0 = 0 by decide,pow_zero]
      linarith
    exact le_trans (by exact_mod_cast Nat.pow_log_le_self 2 a : (2:ℝ)^Nat.log 2 n ≤ n) size
  have h : (2:ℝ)^k ≤ 4*X := by unfold k; rw [pow_succ]; linarith only [t]
  apply mul_le_mul_of_nonneg_right _ sn
  rw [show (8:ℝ) = 2^3 by norm_num,← pow_mul,mul_comm 3 k,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h 3).trans_eq (by ring)

end BabaiDiameter.Coordinates
