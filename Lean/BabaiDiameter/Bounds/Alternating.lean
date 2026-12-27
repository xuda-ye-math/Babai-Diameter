import BabaiDiameter.Classification.Transport
import BabaiDiameter.Alternating

set_option autoImplicit false

namespace BabaiDiameter
open Real
universe u
variable {G : Type u} [Group G]

theorem alternating_order {n : ℕ} (hn : 5 ≤ n) (e : G ≃* alternatingGroup (Fin n)) :
    2 * Nat.card G = n.factorial := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rw [Nat.card_congr e.toEquiv, two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_fin]

theorem alternating_min_degree {n m : ℕ} (hn : 5 ≤ n)
    (e : G ≃* alternatingGroup (Fin n)) (f : G →* Equiv.Perm (Fin m))
    (inj : Function.Injective f) : n ≤ m := by
  have size := Nat.card_le_card_of_injective f inj
  rw [Nat.card_perm, Nat.card_fin] at size
  by_contra! low
  obtain _ | n := n
  · omega
  have small := size.trans (Nat.factorial_le (Nat.le_of_lt_succ low))
  have eq := alternating_order hn e
  rw [Nat.factorial_succ] at eq
  have lt := Nat.mul_lt_mul_of_pos_right (show 2 < n+1 by omega) (Nat.factorial_pos n)
  omega

private theorem factorial_lower (j : ℕ) : 2^j ≤ (j+1).factorial := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ', Nat.factorial_succ (j+1)]
    exact Nat.mul_le_mul (by omega) ih

theorem alternating_degree {n : ℕ} (hn : 5 ≤ n) (e : G ≃* alternatingGroup (Fin n))
    {X : ℝ} (size : log (Nat.card G) ≤ X) : (n : ℝ) ≤ 2 * X + 2 := by
  have h : 2^(n-2) ≤ Nat.card G := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [alternating_order hn e, ← pow_succ']
    have fact := factorial_lower (n-2+1)
    rwa [show n-2+1+1 = n by omega] at fact
  have hreal : (2:ℝ)^(n-2) ≤ (Nat.card G : ℝ) := by exact_mod_cast h
  have hl := (log_le_log (by positivity) hreal).trans size
  rw [log_pow, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] at hl
  have nn : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  linarith [mul_le_mul_of_nonneg_left Vtlean.NonVN.half_le_log_two (sub_nonneg.mpr nn)]

/-- Polynomial in the paper's size parameter X on every alternating copy. -/
theorem alternating_branch {c n : ℕ}
    (poly : ∀ m : ℕ, 5 ≤ m → ∀ A : Set (alternatingGroup (Fin m)),
      Subgroup.closure A = ⊤ → (SimpleGraph.mulCayley A).diam ≤ m ^ c)
    [Finite G] [Nontrivial G] (hn : 5 ≤ n) (e : G ≃* alternatingGroup (Fin n))
    (S : Set G) (gen : Subgroup.closure S = ⊤) :
    (SimpleGraph.mulCayley S).diam ≤ scale (Nat.card G) ^ (3*c) := by
  have simple : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (by rwa [Nat.card_fin])
  have hg := map_generates e gen
  have hb := poly n hn _ hg
  have words := (diam_le_iff_words hg (Nat.cast_nonneg (α := ℝ) (n ^ c))).mp
    (Nat.cast_le.mpr hb)
  have d := (diam_le_iff_words gen (Nat.cast_nonneg _)).mpr (words.pullback e)
  apply (Nat.cast_le.mp d).trans
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  let X := scale (Nat.card G)
  have hnX : n ≤ 2 * X + 2 := by
    have b : (n : ℝ) ≤ 2 * (X : ℝ) + 2 := alternating_degree hn e (Nat.le_ceil _)
    exact_mod_cast b
  have two : 2 ≤ X := by omega
  calc
    n ≤ 2 * X + 2 := hnX
    _ ≤ 2^2 * X := by omega
    _ ≤ X^2 * X := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left two _)
    _ = X^3 := (pow_succ _ _).symm

theorem alternating_branch_uniform :
    ∃ b : ℕ, ∀ (T : Type u) [Group T] [Finite T] [Nontrivial T] (n : ℕ), 5 ≤ n →
      (T ≃* alternatingGroup (Fin n)) → ∀ S : Set T, Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).diam ≤ scale (Nat.card T) ^ b := by
  obtain ⟨c, h⟩ := alternating_polynomial
  refine ⟨3*c, ?_⟩
  intro T _ _ _ n hn e S gen
  exact alternating_branch h hn e S gen

end BabaiDiameter
