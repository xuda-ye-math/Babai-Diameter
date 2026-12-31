import BabaiDiameter.LogLog.BridgeIntervalAccumulate

/-! Minkowski inequalities for derivative columns and random errors. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Path
variable {ι : Type} [Fintype ι] {d : ℕ}

theorem square_triangle (x y z : ι → ℝ) (p : ∀ i, 0 ≤ z i) (le : ∀ i, z i ≤ x i+y i) :
    √(∑ i, z i^2) ≤ √(∑ i, x i^2)+√(∑ i, y i^2) := by
  have a : ∑ i, z i^2 ≤ ∑ i, (x i^2+2*(x i*y i)+y i^2) := by
    exact Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ (p i) (le i) 2).trans_eq (by ring)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,← Finset.mul_sum] at a
  apply sqrt_le_iff.mpr
  constructor
  · positivity
  · rw [add_sq,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    linarith only [a,sum_mul_le_sqrt_mul_sqrt Finset.univ x y]

theorem hs_triangle (A B : E d →L[ℝ] E d) :
    √(hs2 (A+B)) ≤ √(hs2 A) + √(hs2 B) := by
  apply square_triangle _ _ _ (fun _ => norm_nonneg _)
  exact fun i => norm_add_le _ _

theorem law_triangle (μ : Law ι) (x y z : ι → E d)
    (h : ∀ i, ‖z i‖ ≤ ‖x i‖+‖y i‖) :
    √(μ.ex (fun i => ‖z i‖^2)) ≤ √(μ.ex (fun i => ‖x i‖^2)) + √(μ.ex (fun i => ‖y i‖^2)) := by
  have b := square_triangle (fun i => √(μ.mass i) * ‖x i‖)
    (fun i => √(μ.mass i) * ‖y i‖) (fun i => √(μ.mass i) * ‖z i‖)
    (fun _ => by positivity) (fun i => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (h i) (sqrt_nonneg _))
  simp only [mul_pow,sq_sqrt (μ.mass_nonneg _)] at b
  simpa only [Law.ex_eq_sum_mass] using b

omit [Fintype ι] in
theorem law_lipschitz (μ : Law ι) (x y : ι → E d)
    {k : ℝ} (kp : 0 ≤ k) (h : ∀ i, ‖x i‖ ≤ k * ‖y i‖) :
    √(μ.ex (fun i => ‖x i‖^2)) ≤ k * √(μ.ex (fun i => ‖y i‖^2)) := by
  have a := μ.ex_mono fun i => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
  simp only [mul_pow, Law.ex_const_mul] at a
  exact (sqrt_le_sqrt a).trans_eq (by rw [sqrt_mul (sq_nonneg _),sqrt_sq kp])

end Path

end BabaiDiameter.LogLog.Bridge
