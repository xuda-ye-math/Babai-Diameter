import BabaiDiameter.LogLog.BridgeScale

/-! Envelope derivative and monotonicity. Moving the inverse point changes
the perturbed minimum only by a quadratic error. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Body

variable {d : ℕ} (K : Body d) {c ε t : ℝ}

theorem minimum_error (hc : 0 < c) (he : 0 < ε) (ht : 0 < t) (w : E d) :
    (fun h => K.value c ε (t+h) w (K.solve c ε t w) - K.minimum c ε w (t+h)) =o[𝓝 0]
      fun h => h := by
  let C := c * (∫ z, ‖z‖ ∂stdGaussian (E d)) / (ε * √t)
  apply quadratic_remainder ((c+ε/2) * C^2)
  intro h
  have b := K.value_bounds hc he (t+h) w (K.solve c ε t w)
  have a : ‖K.solve c ε (t+h) w-K.solve c ε t w‖ ≤ C * ‖h‖ := K.solve_variance_bound hc he ht w h
  rw [Real.norm_of_nonneg b.1]
  apply b.2.trans
  rw [norm_sub_rev,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) a 2) (by positivity)

theorem minimum_derivative (hc : 0 < c) (he : 0 < ε) (ht : 0 < t) (w : E d) :
    HasDerivAt (K.minimum c ε w)
      (LinearMap.trace ℝ (E d) (K.D c t (K.solve c ε t w)).toLinearMap / 2) t := by
  let y := K.solve c ε t w
  have d : HasDerivAt (fun s => K.value c ε s w y)
      (LinearMap.trace ℝ (E d) (K.D c t y).toLinearMap / 2) t :=
    (((K.energy_derivative hc ht y).sub_const ⟪y,w⟫).add_const (‖w‖^2/(2*c))).add_const
      (ε * ‖y-w‖^2/2)
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at d ⊢
  convert d.sub (K.minimum_error hc he ht w) using 1
  funext h
  dsimp only [minimum,y]
  ring

theorem trace_nonneg (hc : 0 < c) (ht : 0 < t) (x : E d) :
    0 ≤ LinearMap.trace ℝ (E d) (K.D c t x).toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  exact Finset.sum_nonneg fun _ _ => (K.D_positive hc ht _).inner_nonneg_right _

theorem minimum_mono (hc : 0 < c) (he : 0 < ε) (w : E d) :
    MonotoneOn (K.minimum c ε w) (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · exact fun s hs => (K.minimum_derivative hc he hs w).continuousAt.continuousWithinAt
  · exact fun s hs => (K.minimum_derivative hc he
      (show 0 < s from interior_subset hs) w).differentiableAt.differentiableWithinAt
  · intro s hs
    have p : 0 < s := interior_subset hs
    rw [(K.minimum_derivative hc he p w).deriv]
    exact div_nonneg (K.trace_nonneg hc p _) (by norm_num)

theorem trace_mean (hc : 0 < c) (he : 0 < ε) (ht : 0 < t) (w : E d) :
    ∃ s ∈ Ioo (t/2) t, LinearMap.trace ℝ (E d) (K.D c s (K.solve c ε s w)).toLinearMap * t =
      4 * (K.minimum c ε w t - K.minimum c ε w (t/2)) := by
  have pos : 0 < t/2 := by positivity
  obtain ⟨s,hs,b⟩ := exists_hasDerivAt_eq_slope (K.minimum c ε w)
    (fun r => LinearMap.trace ℝ (E d) (K.D c r (K.solve c ε r w)).toLinearMap / 2)
    (show t/2 < t by linarith)
    (fun r h => (K.minimum_derivative hc he (pos.trans_le h.1) w).continuousAt.continuousWithinAt)
    (fun r h => K.minimum_derivative hc he (pos.trans h.1) w)
  refine ⟨s,hs,?_⟩
  rw [eq_div_iff (by linarith : t-t/2 ≠ 0)] at b
  linarith only [b]

end Body

end BabaiDiameter.LogLog.Bridge
