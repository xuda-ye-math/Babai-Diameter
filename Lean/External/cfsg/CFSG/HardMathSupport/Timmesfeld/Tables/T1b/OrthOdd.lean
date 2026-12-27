module

public import CFSG.ClassicalInvolution.Orders.OrthogonalIndex
public import CFSG.LocalAnalysis.ComponentInitial.OrthogonalModelOuterTwoPart

public section

namespace CFSG.HardMathSupport.Timmesfeld.Tables.T1b

open Matrix Subgroup QuadraticMap
  CFSG.ComponentClassification.CatalogueBOrthogonalPointData
  CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
  CFSG.ComponentClassification.CatalogueBOrthogonalSemilinearFiltration
  CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.OrthogonalOuter

theorem card_abelianization_two_pow_of_bound {K : Type} [Field K] [Finite K] {ι : Type}
    [Fintype ι] [DecidableEq ι] {d ℓ : ℕ} (e : ι ≃ Fin d) (Q₀ : QuadraticForm K (ι → K))
    (hab : IsometryAbelianizationBound ℓ Q₀) :
    ∃ k : ℕ, Nat.card (Group.Abelianization (matrixIsometries (reindexQuadraticForm e Q₀))) = 2 ^ k := by
  rw [card_abelianization_matrixIsometries_reindex]
  have hP : IsPGroup 2 (Group.Abelianization (TauCeti.QuadraticMap.orthogonalGroup Q₀)) := fun x => by
    obtain ⟨c, hc⟩ := hab.1.exponent_dvd_p
    refine ⟨1, ?_⟩
    rw [pow_one, hc, pow_mul, Monoid.pow_exponent_eq_one, one_pow]
  exact hP.exists_card_eq

end CFSG.HardMathSupport.Timmesfeld.Tables.T1b
