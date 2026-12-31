import BabaiDiameter.LogLog.ShiftSpaceFixedFrequency

/-! A short nonzero fixed element from small character values and local differences. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Finset Polynomial
open scoped Classical

theorem shift_fixed {M I Ω : Type} [AddCommGroup M] [Finite M] [Nontrivial M]
    [Fintype I] [DecidableEq I] [Fintype Ω] {D Z : ℕ}
    (P : Set (M →+ AddCircle (1 : ℝ))) (X₀ : Set M) (a : FreeGroup I → M →+ M)
    (act : ∀ x u v, a (u * v) x = a v (a u x)) (one : ∀ x, a 1 x = x)
    (comm : ∀ u v x, a u (a v x) = a v (a u x))
    (size : Real.log (Nat.card M) ≤ (Z : ℝ))
    (gen : AddSubgroup.closure X₀ = ⊤) (sep : ∀ y, (∀ χ ∈ P, χ y = 0) → y = 0)
    (small : ∀ x ∈ X₀, ∀ χ ∈ P, ∀ u : FreeGroup I,
      u.toWord.length ≤ Z ^ 80 → ‖χ (a u x)‖ ≤ (Z : ℝ)⁻¹ ^ 40)
    (large : 10 ^ 10 ≤ Z) (low : 2 ≤ D) (slow : D ^ 1000 ≤ Z)
    (hi : Fintype.card I ≤ 4 * Z)
    (B : Ω → Type) [∀ i, CommGroup (B i)] [∀ i, Finite (B i)]
    (β : ∀ i, FreeGroup I →* B i) (onto : ∀ i, Function.Surjective (β i))
    (ble : ∀ i, Nat.card (B i) ^ 100 ≤ Z) (μ : Ω → ℝ) (nonneg : ∀ i, 0 ≤ μ i)
    (mass : ∀ i, ∑ j ∈ univ.filter
      (fun j => ¬ Function.Surjective (fun u : FreeGroup I => (β i u, β j u))), μ j ≤ 1 / 32)
    (total : 1 ≤ ∑ i, μ i)
    (short : M → ℝ) (short0 : short 0 = 0) (sub : ∀ x y, short (x + y) ≤ short x + short y)
    (tr : ∀ u : FreeGroup I, u.toWord.length ≤ Z ^ 5 →
      ∀ x, short (a u x) ≤ short x + 4 * (Z : ℝ) ^ 21)
    (test : ∀ x, (∀ χ ∈ P, ‖χ x‖ < 1 / 8) → short x ≤ (Z : ℝ) ^ 276)
    (diff : ∀ x, ∀ bad : Finset Ω, (∑ i ∈ bad, μ i) ≤ 1 / 32 →
      (∀ i, i ∉ bad → ∃ (u : FreeGroup I) (y : M), u.toWord.length ≤ Z ^ 3 ∧ β i u = 1 ∧
        short y ≤ (Z : ℝ) ^ 280 ∧ a u y - y = x) → x = 0)
    (rel : ∀ b : FreeGroup I, b.toWord.length ≤ Z ^ 5 →
      ∃ f : ℤ[X], f.Monic ∧ f.natDegree ≤ D ∧ (∀ j, |f.coeff j| ≤ 1) ∧
        ∀ x ∈ X₀, ∑ j ∈ range (f.natDegree + 1), f.coeff j • a (b ^ j) x = 0) :
    ∃ z : M, z ≠ 0 ∧ short z ≤ (Z : ℝ) ^ 276 ∧ (∀ u, a u z = z) ∧
      ∀ χ ∈ P, ‖χ z‖ ≤ (Z : ℝ)⁻¹ ^ 40 := by
  have zp : 0 < (Z : ℝ) := Nat.cast_pos.mpr (by omega)
  have le : (Z : ℝ)⁻¹ ^ 40 ≤ (Z : ℝ)⁻¹ ^ 8 := by
    apply pow_le_pow_of_le_one (by positivity) _ (by decide)
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ Z by omega))
  let d : Fixed.Data M I :=
    ⟨⟨Z, (Z : ℝ)⁻¹ ^ 40, P, X₀, a, act, one, comm, size, by omega, by positivity, le,
      gen, sep, small⟩, D, large, low, slow, rfl, short, short0, sub, tr, test, rel⟩
  obtain ⟨k, ⟨C⟩⟩ := Fixed.exists_model d
  obtain ⟨h⟩ := Fixed.exists_peak C
  exact h.witness (h.trivial_frequency hi B β onto ble μ nonneg mass total diff)

end BabaiDiameter.LogLog
