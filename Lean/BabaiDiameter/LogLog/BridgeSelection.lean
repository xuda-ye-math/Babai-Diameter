import BabaiDiameter.LogLog.BridgeBudget

/-! Choice of a smoothing variance at the actual center. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Body

variable {d : ℕ} (K : Body d) {w p u : E d} {c ε σ J ρ : ℝ} {D : Set (E d)}

theorem selection (h1 : 1 ≤ c) (h2 : c ≤ 2) (he : 0 < ε) (e1 : ε ≤ 1)
    (hs : 0 < σ) (hj : 0 ≤ J) (hr : 0 ≤ ρ)
    (hp : p ∈ K.carrier) (close : ‖p-w‖ ≤ ρ) (angle : |⟪w,p-w⟫| ≤ ρ^2/2)
    (small : ρ^2 ≤ ε*σ^2*J) (ne : D.Nonempty)
    (compare : ∀ z ∈ D, ∀ q ∈ K.carrier,
      σ*⟪z,q-p⟫ + ((c-1)/c)*⟪p,q-p⟫ ≤ σ^2 * J)
    (budget : (∫ z, Metric.infDist (z+u) D ^ 2 ∂stdGaussian (E d)) + ε*‖u‖^2 ≤ 2000*J) :
    ∃ t ∈ Icc (σ^2/2) (σ^2),
      LinearMap.trace ℝ (E d) (K.D c t (K.solve c ε t w)).toLinearMap +
        ε/σ^2*‖K.solve c ε t w-w‖^2 ≤ 50000*J := by
  have hc := lt_of_lt_of_le zero_lt_one h1
  have pos := sq_pos_of_pos hs
  obtain ⟨t,ht,m⟩ := K.trace_mean hc he pos w
  have low := K.minimum_lower h1 he e1 hp close angle small
  have high := K.minimum_upper h1 h2 he e1 hs hj hr close angle small ne compare budget
  have tp : 0 < t := (show 0 < σ^2/2 by positivity).trans ht.1
  have bound : K.minimum c ε w t ≤ K.minimum c ε w (σ^2) :=
    K.minimum_mono hc he w tp pos ht.2.le
  have a : LinearMap.trace ℝ (E d) (K.D c t (K.solve c ε t w)).toLinearMap ≤ 21000*J := by
    apply (mul_le_mul_iff_left₀ pos).mp
    linarith only [m,low (σ^2/2),high,mul_nonneg pos.le hj,
      mul_nonneg he.le (sq_nonneg ‖K.solve c ε (σ^2/2) w-w‖)]
  have b : ε/σ^2*‖K.solve c ε t w-w‖^2 ≤ 21000*J := by
    rw [div_mul_eq_mul_div,div_le_iff₀ pos]
    linarith only [low t,bound,high,mul_nonneg pos.le hj]
  exact ⟨t,⟨ht.1.le,ht.2.le⟩,by linarith only [a,b,hj]⟩

end Body

end BabaiDiameter.LogLog.Bridge
