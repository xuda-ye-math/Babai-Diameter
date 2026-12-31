import BabaiDiameter.LogLog.CycloFreeWord

/-! A short free group element and its integral projection for a rational action. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Polynomial

theorem short_projection {I : Type} [DecidableEq I] {d D Z : ℕ} [NeZero d]
    (d2 : 2 ≤ D) (large : 10^10 ≤ Z) (small : D^1000 ≤ Z) (dim : d ≤ 2*Z)
    (T : FreeGroup I →* Matrix (Fin d) (Fin d) ℚ)
    (comm : ∀ g k, Commute (T g) (T k))
    (bound : ∀ b : FreeGroup I, b.toWord.length ≤ Z^77 →
      ∀ i j, |((T b i j:ℚ):ℝ)| ≤ Real.exp (20*(Z:ℝ)^2))
    (rel : ∀ b : FreeGroup I, b.toWord.length ≤ Z^5 →
      ∃ f : ℤ[X], f.Monic ∧ f.natDegree ≤ D ∧ aeval (T b) f = 0) :
    let U := complexShift T
    ∃ (b : FreeGroup I) (n : ℕ) (P : ℤ[X]),
      b.toWord.length ≤ D^10 ∧ 1 ≤ n ∧ n ≤ 2*D^2 ∧ P.natDegree ≤ 10*D^6 ∧
      let A := U b
      let J := aeval A P
      J ≠ 0 ∧ (∀ g, (U g)^n * J = J) ∧
      (∃ z : ℂ, IsPrimitiveRoot z n ∧ ∃ x, J x ≠ 0 ∧ A (J x) = z • J x) ∧
      (∀ (v : (Fin d → ℂ) →ₗ[ℂ] ℂ) (x : Fin d → ℂ) (δ : ℝ), 0 ≤ δ →
        (∀ i : ℕ, i ≤ Z^6 → ‖v ((A^i) x)‖ ≤ δ) → ‖v (J x)‖ ≤ (D:ℝ)^34 * δ) ∧
      (n = 1 → ∀ (v : (Fin d → ℂ) →ₗ[ℂ] ℂ) (x : Fin d → ℂ) (δ : ℝ), 0 ≤ δ →
        (∀ i : ℕ, i ≤ Z^6 → ‖v ((A^i) x)‖ ≤ δ) → ‖v (J x)‖ ≤ δ) := by
  have dim' : Module.finrank ℂ (Fin d → ℂ) ≤ 2*Z := by
    rw [Module.finrank_pi,Fintype.card_fin]
    exact dim
  have commute (g k : FreeGroup I) : Commute (complexShift T g) (complexShift T k) :=
    (comm g k).map (Cyclo.complexify d)
  obtain ⟨w,n,P,letters,len,rest⟩ :=
    joint_projection d2 large small dim' (Set.range FreeGroup.of) (FreeGroup.closure_range_of I)
      (complexShift T) commute (Cyclo.free_frequencies d2 large small dim T bound rel)
  exact ⟨w.prod,n,P,(Cyclo.length_product w letters).trans len,rest⟩

end BabaiDiameter.LogLog
