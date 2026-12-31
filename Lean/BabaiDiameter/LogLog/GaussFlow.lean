import BabaiDiameter.LogLog.GaussFlowSum
import BabaiDiameter.LogLog.GaussBase

/-! A small mean square posterior covariance discrepancy forces small observation entropy. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss

open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ] (μ : Law Λ) (A : Λ → Matrix I I ℂ)

theorem flow {K : ℝ} (big : 10^30 ≤ K) (pd : ∀ i, (A i).PosDef)
    (lo : ∀ i, (1/K^4) • (1:Matrix I I ℂ) ≤ A i)
    (hi : ∀ i, A i ≤ (1000*K) • (1:Matrix I I ℂ))
    (small : obs μ A (fun z =>
      (∑ i, (posterior μ A z).mass i • (A i-1)).frobeniusNorm^2) ≤ (Fintype.card I:ℝ)/K^18) :
    obs μ A (fun z => Real.log (like μ A z)) ≤ (Fintype.card I:ℝ)/K^2 :=
  Flow.Setup.total_bound μ ⟨big,pd,lo,hi⟩ small

end BabaiDiameter.LogLog.Gauss
