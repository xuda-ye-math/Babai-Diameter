import BabaiDiameter.LogLog.CycloEigenOrder

/-! Finite frequencies and a uniform block bound for rational shifts. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Polynomial Cyclo

theorem finite_frequencies {D Z n : ℕ} (d2 : 2 ≤ D) (large : 10^10 ≤ Z)
    (small : D^1000 ≤ Z) (dim : n ≤ 2*Z) (A : Matrix (Fin n) (Fin n) ℚ)
    (inv : IsUnit A) (f : ℤ[X]) (mon : f.Monic) (deg : f.natDegree ≤ D)
    (rel : aeval A f = 0)
    (bound : ∀ i j, |(((A^(Z^6)) i j : ℚ):ℝ)| ≤ Real.exp (20*(Z:ℝ)^2)) :
    let U := Matrix.toLin' (A.map (algebraMap ℚ ℂ))
    ∃ S : Finset ℂ, S.card ≤ D ∧ (∀ z ∈ S, 1 ≤ orderOf z ∧ orderOf z ≤ 2*D^2) ∧
      (∀ z, Module.End.HasEigenvalue U z ↔ z ∈ S) ∧
      (∀ z, Module.End.maxGenEigenspace U z ≤ LinearMap.ker ((U - z • 1)^D)) ∧
      (∀ w : Fin n → ℂ, ∃ u : ℂ → (Fin n → ℂ),
        w = ∑ z ∈ S, u z ∧ ∀ z ∈ S, ((U - z • 1)^D) (u z) = 0) := by
  let U := Matrix.toLin' (A.map (algebraMap ℚ ℂ))
  have zero : aeval U (f.map (algebraMap ℤ ℂ)) = 0 := complexify_relation rel
  have pn := (mon.map (algebraMap ℤ ℂ)).ne_zero
  have le := (mon.natDegree_map (algebraMap ℤ ℂ)).le.trans deg
  obtain ⟨S,size,spec⟩ := spectrum_size pn le zero
  have kill := block_exponent pn le zero
  refine ⟨S,size,?_,spec,kill,spectrum_sum spec kill⟩
  intro z hz
  exact eigen_order d2 large small dim inv mon deg rel bound ((spec z).mpr hz)

end BabaiDiameter.LogLog
