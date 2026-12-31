import BabaiDiameter.LogLog.ShiftSpaceOrbitBounds
import BabaiDiameter.LogLog.ShiftSpaceOrbitProjection

/-! Short orbit-dependent expressions for one common nonzero operator. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Finset Orbit
open scoped Classical

theorem orbit_words {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
    {Z n : ℕ} (large : 10 ^ 10 ≤ Z) (hi : Fintype.card I ≤ 4 * Z)
    (nn : 1 < n) (nle : n ^ 100 ≤ Z)
    (B : Ω → Type) [∀ i, CommGroup (B i)] [∀ i, Finite (B i)]
    (β : ∀ i, FreeGroup I →* B i) (_onto : ∀ i, Function.Surjective (β i))
    (ble : ∀ i, Nat.card (B i) ^ 100 ≤ Z) (μ : Ω → ℝ) (nonneg : ∀ i, 0 ≤ μ i)
    (mass : ∀ i, ∑ j ∈ univ.filter
      (fun j => ¬ Function.Surjective (fun u : FreeGroup I => (β i u, β j u))), μ j ≤ 1 / 32)
    {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (dim : Module.finrank ℂ E ≤ 2 * Z) (R : FreeGroup I →* Module.End ℂ E)
    (comm : ∀ g k, Commute (R g) (R k)) (law : ∀ g, R g ^ n = 1)
    (peak : ∃ g z x, IsPrimitiveRoot (z : ℂ) n ∧ x ≠ 0 ∧ R g x = z • x) :
    ∃ (A : Module.End ℂ E) (bad : Finset Ω), A ≠ 0 ∧ (∑ i ∈ bad, μ i) ≤ 1 / 32 ∧
      ∀ i, i ∉ bad → ∃ (u : FreeGroup I) (c : List (FreeGroup I)),
        u.toWord.length ≤ Z ^ 3 ∧ β i u = 1 ∧ 2 * c.length ≤ Z ^ 2 ∧
        (∀ v ∈ c, v.toWord.length + u.toWord.length ≤ Z ^ 5) ∧
        (c.map R).sum * (R u - 1) = A := by
  obtain ⟨g, z, x, hz, ne, hx⟩ := peak
  obtain ⟨p, d, hp, pn, J, f, b, ψ, j, eig, tors, hit⟩ :=
    prime_characters R comm nn law g hz ne hx
  obtain ⟨l, big, cost⟩ := sample_size large hp pn nle
  have few : Fintype.card J < p ^ l := by
    rw [← Module.finrank_eq_card_basis b]
    exact dim.trans_lt big
  obtain ⟨c, A, count, nz, common⟩ := common_operator hp few R b ψ eig tors j g hit
  obtain ⟨bad, cheap, good⟩ := exceptions β (ψ j) g hp (tors j) μ nonneg mass
  refine ⟨A, bad, nz, cheap, ?_⟩
  intro i ok
  obtain ⟨u, hu, same⟩ := good i ok
  choose rep short first second using short_pair large hi nn nle (β i) (ble i) R comm law
  refine ⟨rep (u ^ d), c.map rep, short _, ?_, ?_, ?_, ?_⟩
  · rw [second, map_pow, hu, one_pow]
  · rwa [List.length_map, count]
  · intro v hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
    exact (Nat.add_le_add (short w) (short _)).trans (support_cost large)
  · rw [List.map_map, show R ∘ rep = R from funext first, first, common u same]

end BabaiDiameter.LogLog
