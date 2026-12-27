import BabaiDiameter.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A finite test family for simultaneous displacement bounds.
A binary packing argument works even for an infinite family of tests. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real Finset
variable {G : Type*} [Group G] {ι : Type*} {n : ℕ} {δ ε X : ℝ}

theorem order_lt_binary [Finite G] (xp : 0 < X) (size : log (Nat.card G) ≤ X) :
    Nat.card G < 2^⌈2*X⌉₊ := by
  have l : (1:ℝ)/2 < log 2 := by
    have e : exp 1 < (2:ℝ)^2 := exp_one_lt_three.trans (by norm_num)
    have z := (lt_log_iff_exp_lt (by norm_num : 0 < (2:ℝ)^2)).mpr e
    rw [log_pow, Nat.cast_ofNat] at z
    linarith
  have p : 0 < (⌈2*X⌉₊:ℝ) := (by positivity : 0 < 2*X).trans_le (Nat.le_ceil _)
  have high : log (Nat.card G) < log ((2:ℝ)^⌈2*X⌉₊) := by
    rw [log_pow]
    linarith [mul_lt_mul_of_pos_left l p, Nat.le_ceil (2*X)]
  exact_mod_cast (log_lt_log_iff (Nat.cast_pos.mpr Nat.card_pos) (by positivity)).mp high

theorem determining_tests [Finite G] (W : Set G) (m : ι → G → ℝ)
    (unit : ∀ i, m i 1 = 0)
    (subadd : ∀ i x y, m i (x*y) ≤ m i x + m i y)
    (symm : ∀ i x, m i x⁻¹ = m i x)
    (order : Nat.card G < 2^n) (nn : 0 ≤ δ) (gap : 2*n*δ ≤ ε) :
    ∃ T : Finset ι, T.card < n ∧
      ∀ x ∈ W, (∀ i ∈ T, m i x ≤ δ) → ∀ j, m j x ≤ ε := by
  classical
  let _ := Fintype.ofFinite G
  by_contra! fail
  have pack (k : ℕ) (T : Finset ι) (room : T.card + k ≤ n) :
      ∃ A : Finset G, 2^k ≤ A.card ∧ ∀ x ∈ A, ∀ i ∈ T, m i x ≤ k * δ := by
    induction k generalizing T with
    | zero =>
      refine ⟨{1}, by simp, ?_⟩
      intro x hx i _
      rw [mem_singleton.mp hx, unit, Nat.cast_zero, zero_mul]
    | succ k ih =>
      obtain ⟨x,_,small,i,large⟩ := fail T (by omega)
      obtain ⟨A,big,close⟩ := ih (insert i T) (by have := card_insert_le i T; omega)
      let B := A.image (fun y => x*y)
      have eq : B.card = A.card := card_image_of_injective _ (fun _ _ h => mul_left_cancel h)
      have dj : Disjoint A B := by
        refine disjoint_left.mpr ?_
        intro z hz hb
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
        have xy := subadd i (x*y) y⁻¹
        rw [mul_inv_cancel_right, symm] at xy
        have kn : (k:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
        linarith only [large, xy, close _ hz _ (mem_insert_self i T),
          close _ hy _ (mem_insert_self i T), gap, mul_le_mul_of_nonneg_right kn nn]
      refine ⟨A ∪ B, ?_, ?_⟩
      · rw [card_union_of_disjoint dj, eq, ← two_mul, pow_succ']
        exact Nat.mul_le_mul_left 2 big
      · intro z hz j hj
        rw [Nat.cast_succ, add_mul, one_mul]
        rcases mem_union.mp hz with h | h
        · exact (close _ h _ (mem_insert_of_mem hj)).trans (le_add_of_nonneg_right nn)
        obtain ⟨y,hy,rfl⟩ := mem_image.mp h
        rw [add_comm]
        exact (subadd _ _ _).trans (add_le_add (small _ hj) (close _ hy _ (mem_insert_of_mem hj)))
  obtain ⟨A,big,_⟩ := pack n ∅ (by simp)
  rw [Nat.card_eq_fintype_card] at order
  exact order.not_ge (big.trans (card_le_univ A))

end BabaiDiameter
