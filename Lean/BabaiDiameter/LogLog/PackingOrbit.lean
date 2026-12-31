import BabaiDiameter.LogLog.PackingOrbitResult

/-! Groups of sufficiently large order per point have a transitive
quotient action with large stabilizer orbits after fixing three points. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Packing
open Real

namespace Orbit

private theorem alternative {I : Type} [Finite I] {K : Subgroup (Equiv.Perm I)} (big : Large K) :
    Result K (Nat.card I) ∨ Drop K := by
  by_cases trans : Transitive K
  · by_cases rich : Rich K
    · exact Or.inl (direct big trans rich)
    · exact Or.inr (components big trans rich)
  · exact Or.inr (split_action big trans)

theorem descend (d : ℕ) {I : Type} [Finite I] (K : Subgroup (Equiv.Perm I))
    (eq : d = Nat.card I) (big : Large K) : Result K d := by
  induction d using Nat.strong_induction_on generalizing I with
  | ind d ih =>
    subst d
    rcases alternative big with final|⟨J,finite,lt,p,h⟩
    · exact final
    exact pull p.rangeRestrict p.rangeRestrict_surjective lt.le (ih _ lt p.range rfl h)

end Orbit

theorem orbit_quotient {I : Type} [Fintype I] (K : Subgroup (Equiv.Perm I))
    (big : 10^7*(Fintype.card I:ℝ) < Real.log (Nat.card K)) :
    ∃ n : ℕ, 100 ≤ n ∧ n ≤ Fintype.card I ∧ ∃ p : K →* Equiv.Perm (Fin n),
      (∀ i j, ∃ g, p g i = j) ∧
      ∀ S : Finset (Fin n), S.card ≤ 3 → ∀ b : Fin n, b ∉ S →
        100 ≤ Nat.card {y : Fin n // ∃ g, (∀ z ∈ S, p g z = z) ∧ p g b = y} := by
  rw [← Nat.card_eq_fintype_card] at big ⊢
  exact Orbit.descend _ K rfl big

end BabaiDiameter.LogLog.Packing
