import BabaiDiameter.Basic
import Improved.Main

/-! Assumption 1 and the input to the alternating case of Lemma 7.2. -/

set_option autoImplicit false
namespace BabaiDiameter

def AlternatingPolynomial : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, 5 ≤ n → ∀ S : Set (alternatingGroup (Fin n)),
    Subgroup.closure S = ⊤ → (SimpleGraph.mulCayley S).diam ≤ n ^ c

/-- The constant is chosen before the degree, so a single exponent absorbs it. -/
theorem absorb_prefactor (K n : ℕ) (hn : 5 ≤ n) : K * n ^ 18 ≤ n ^ (K + 18) := by
  have h : K ≤ n ^ K := (Nat.lt_pow_self (show 1 < n by omega)).le
  rw [Nat.pow_add]
  exact Nat.mul_le_mul_right _ h

/-- Assumption 1 with explicit word witnesses, for all generating sets at once. -/
theorem alternating_words :
    ∃ c : ℕ, ∀ n : ℕ, 5 ≤ n → ∀ S : Set (alternatingGroup (Fin n)),
      Subgroup.closure S = ⊤ →
      (SimpleGraph.mulCayley S).diam ≤ n ^ c ∧
      ∀ g : alternatingGroup (Fin n), ∃ w : List (alternatingGroup (Fin n)),
        (∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) ∧ w.length ≤ n ^ c ∧ w.prod = g := by
  obtain ⟨K, h⟩ := Diameter250.alternating_diameter_sharp
  refine ⟨K + 18, ?_⟩
  intro n hn S hs
  obtain ⟨hd, hw⟩ := h n S hs
  have hK := absorb_prefactor K n hn
  refine ⟨hd.trans hK, ?_⟩
  intro g
  obtain ⟨w, letters, len, prod⟩ := hw g
  exact ⟨w, letters, len.trans hK, prod⟩

theorem alternating_polynomial : AlternatingPolynomial := by
  obtain ⟨c, h⟩ := alternating_words
  exact ⟨c, fun n hn S hs => (h n hn S hs).1⟩

end BabaiDiameter
