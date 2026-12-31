import BabaiDiameter.LogLog.BridgeTrial

/-! Lower and upper budgets for the penalized potential. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Body

variable {d : ℕ} (K : Body d) {w p u : E d} {c ε σ J ρ : ℝ} {D : Set (E d)}

theorem minimum_lower (h1 : 1 ≤ c) (he : 0 < ε) (e1 : ε ≤ 1)
    (hp : p ∈ K.carrier) (close : ‖p-w‖ ≤ ρ) (angle : |⟪w,p-w⟫| ≤ ρ^2/2)
    (small : ρ^2 ≤ ε*σ^2*J) (t : ℝ) :
    ε * ‖K.solve c ε t w-w‖^2/4 - 2*σ^2*J ≤ K.minimum c ε w t := by
  let y := K.solve c ε t w
  have b := (abs_le.mp (K.P_change_bound h1 he e1 close angle t y)).1
  have g : 2*ρ^2/ε ≤ 2*σ^2*J := by rw [div_le_iff₀ he]; linarith only [small]
  change ε * ‖y-w‖^2/4 - 2*σ^2*J ≤ K.P c t w y + ε * ‖y-w‖^2/2
  linarith only [K.P_nonneg (lt_of_lt_of_le zero_lt_one h1) hp t y,b,g]

private theorem trial_distance (hs : 0 < σ) (hr : 0 ≤ ρ) (close : ‖p-w‖ ≤ ρ) (u : E d) :
    ‖p+σ • u-w‖^2 ≤ 2*σ^2*‖u‖^2 + 2*ρ^2 := by
  rw [show p+σ • u-w = (p-w)+σ • u by abel,norm_add_sq_real,norm_smul,
    Real.norm_of_nonneg hs.le]
  have a := real_inner_le_norm (p-w) (σ • u)
  rw [norm_smul,Real.norm_of_nonneg hs.le] at a
  linarith only [a,(sq_le_sq₀ (norm_nonneg _) hr).mpr close,sq_nonneg (‖p-w‖ - σ * ‖u‖)]

theorem minimum_upper (h1 : 1 ≤ c) (h2 : c ≤ 2) (he : 0 < ε) (e1 : ε ≤ 1)
    (hs : 0 < σ) (hj : 0 ≤ J) (hr : 0 ≤ ρ)
    (close : ‖p-w‖ ≤ ρ) (angle : |⟪w,p-w⟫| ≤ ρ^2/2) (small : ρ^2 ≤ ε*σ^2*J)
    (ne : D.Nonempty) (compare : ∀ z ∈ D, ∀ q ∈ K.carrier,
      σ*⟪z,q-p⟫ + ((c-1)/c)*⟪p,q-p⟫ ≤ σ^2 * J)
    (budget : (∫ z, Metric.infDist (z+u) D ^ 2 ∂stdGaussian (E d)) + ε*‖u‖^2 ≤ 2000*J) :
    K.minimum c ε w (σ^2) ≤ 5000*σ^2*J := by
  have hc := lt_of_lt_of_le zero_lt_one h1
  let y := p+σ • u
  have b := (abs_le.mp (K.P_change_bound h1 he e1 close angle (σ^2) y)).2
  have g : 2*ρ^2/ε ≤ 2*σ^2*J := by rw [div_le_iff₀ he]; linarith only [small]
  have z : ε * ρ^2 ≤ σ^2 * J := by
    have q := mul_le_mul_of_nonneg_right e1 (mul_nonneg (sq_nonneg σ) hj)
    linarith only [mul_le_mul_of_nonneg_right e1 (sq_nonneg ρ),small,q]
  have a := K.P_trial hc h2 hs ne compare u
  have r : 0 ≤ ∫ z, Metric.infDist (z+u) D ^ 2 ∂stdGaussian (E d) :=
    integral_nonneg fun _ => sq_nonneg _
  apply (K.minimum_le hc he (σ^2) w y).trans
  unfold value
  dsimp only [y] at b ⊢
  linarith only [a,b,g,z,mul_le_mul_of_nonneg_left (trial_distance hs hr close u) he.le,
    mul_nonneg he.le (sq_nonneg ‖p+σ • u-w‖),mul_nonneg (sq_nonneg σ) hj,
    mul_nonneg (sq_nonneg σ) r,mul_le_mul_of_nonneg_left budget (sq_nonneg σ)]

end Body

end BabaiDiameter.LogLog.Bridge
