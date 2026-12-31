import BabaiDiameter.LogLog.BridgeObserveDerivative

/-! Entropy control for a derivative evaluated at a random inverse point. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

open Observation

theorem observe {d : ℕ} {ι : Type} [Fintype ι] (K : Body d) {c t q : ℝ}
    (cp : 0 < c) (cu : c ≤ 2) (tp : 0 < t) (qp : 0 < q)
    (μ : Law ι) (b y : ι → E d) (h : Proxy μ b q) (a w : E d) (n : ℕ) (np : 1 ≤ n) :
    μ.ex (fun i => ‖(K.D c t (y i) - K.D c t w) (b i)‖^2) ≤
      128*q * μ.ex (fun i => (n:ℝ)/t * ‖y i-a‖^2 + hs2 (K.D c t (y i) - K.D c t w) +
        2*LinearMap.trace ℝ (E d) (K.D c t (y i)).toLinearMap / n) := by
  have e := (sensor K cp cu tp a).average (K.D c t w) ((K.D_norm cp.le _ _).trans cu)
    (fun i => offset t a (y i)) h qp n np
  simp_rw [sensor_mean] at e
  rw [← Law.ex_const_mul]
  exact e.trans (μ.ex_mono (fun i => price_bound K cp cu tp qp a w (y i) n))

end BabaiDiameter.LogLog.Bridge
