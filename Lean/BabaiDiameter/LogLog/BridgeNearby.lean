import BabaiDiameter.LogLog.BridgeDisplacement

/-! A trace estimate at any nearby point of a smoothed projection. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Body

variable {d : ℕ} (K : Body d) {p : E d} {ρ ξ c t J : ℝ} {W : E d → ℝ}

theorem nearby (hp : p ∈ K.carrier) (hr : 0 ≤ ρ) (hx : 0 < ξ) (x1 : ξ ≤ 1)
    (hc : c = 1+ξ) (ht : 0 < t) (hw : ∀ z, 0 ≤ W z)
    (hi : Integrable W (stdGaussian (E d))) (hj : log 2 ≤ J)
    (budget : (∫ z, W z ∂stdGaussian (E d)) ≤ 4*J)
    (control : ∀ x ∈ K.carrier, let h := x-p; let q := -2*⟪p,h⟫
      ‖h‖^2 ≤ q ∧ ∀ z, |⟪z,h⟫| ≤ 2*√(W z)*(√q+4*ρ)) (y : E d) :
    LinearMap.trace ℝ (E d) (K.D c t y).toLinearMap ≤
      10000 * (ρ/√t * √J + (‖y-p‖/√t * √J + J)/ξ) := by
  let a := 10*ρ + 8*‖y-p‖/ξ
  let b := 80*√t/ξ
  have pa : 0 ≤ a := by unfold a; positivity
  have pb : 0 ≤ b := by unfold b; positivity
  obtain ⟨i,s⟩ := sqrt_weight hw hi hj budget
  have j : Integrable (fun z => ⟪z,K.V c (y+√t • z)-p⟫) (stdGaussian (E d)) :=
    int_inner IsGaussian.memLp_two_id ((K.V_L2 c (affine_L2 y √t)).sub (memLp_const p))
  have v := integral_mono j ((i.const_mul a).add (hi.const_mul b))
    (K.trace_integrand hp hr hx x1 hc ht hw control y)
  simp only [Pi.add_apply] at v
  rw [integral_add (i.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul] at v
  have bound := v.trans (add_le_add (mul_le_mul_of_nonneg_left s pa)
    (mul_le_mul_of_nonneg_left budget pb))
  rw [K.centered_trace c ht p y]
  apply (mul_le_mul_of_nonneg_left bound (inv_nonneg.mpr (sqrt_nonneg _))).trans
  have jp := (log_pos (show (1:ℝ) < 2 by norm_num)).trans_le hj
  unfold a b
  have tp := sqrt_pos.mpr ht
  field_simp
  linarith only [show 0 ≤ ρ * ξ * √J by positivity,
    show 0 ≤ ‖y-p‖ * √J by positivity,show 0 ≤ √t * J by positivity]

end Body

end BabaiDiameter.LogLog.Bridge
