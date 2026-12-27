import BabaiDiameter.Restriction.Maximum

/-! A family of affine penalties with bounded integer slopes has a mesh
point where the slope of every approximate maximizer is the same. -/
set_option autoImplicit false
namespace BabaiDiameter.Mixing

theorem grid {α : Type*} (n : ℕ) (d : α → ℕ) (bound : ∀ a, d a ≤ n) (F : α → ℝ)
    (P : ℕ → ℝ) (major : ∀ i a, F a - i*(d a:ℝ) ≤ P i) :
    ∃ i ≤ n, ∀ a b, P i - 1/4 ≤ F a - i*(d a:ℝ) →
      P i - 1/4 ≤ F b - i*(d b:ℝ) → d b ≤ d a := by
  by_contra! no
  have : Nonempty α := ⟨(no 0 (Nat.zero_le _)).choose⟩
  choose! a b ha hb lt using no
  have decrease (i : ℕ) (h : i+1 ≤ n) : d (b (i+1)) ≤ d (a i) := by
    have k : i ≤ n := by omega
    have op := major (i+1) (a i)
    have lb := hb (i+1) h
    rw [Nat.cast_add,Nat.cast_one] at op lb
    by_contra! bad
    have gap : (d (a i):ℝ) + 1 ≤ d (b (i+1)) := by exact_mod_cast bad
    linarith only [op,lb,gap,ha i k,major i (b (i+1))]
  have drop (i : ℕ) (hi : i ≤ n) : d (b i) + i ≤ n := by
    induction i with
    | zero => exact bound _
    | succ i ih =>
      have h : i ≤ n := by omega
      have u := ih h
      have v := lt i h
      have w := decrease i hi
      omega
  have u := drop n le_rfl
  have v := lt n le_rfl
  omega

end BabaiDiameter.Mixing
