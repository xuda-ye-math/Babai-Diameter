import BabaiDiameter.LogLog.GaussFlowMotion

/-! The centered velocity is a regression residual plus the covariance discrepancy. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss

open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

variable {Λ : Type} [Fintype Λ] (μ : Law Λ) (A : Λ → Matrix I I ℂ)

namespace Flow

def residual (T : Matrix I I ℂ) (θ : ℝ) (p : E I × E I) :=
  cos θ • p.1 - sin θ • applyM T p.2

def offset (θ h : ℝ) (i : Λ) (p : E I × E I) :=
  (log (like μ (path A θ) (pos θ p))-log (like μ (path A θ) (pos (θ-h) p))) -
    sin h * ⟪score μ (path A θ) (pos θ p),residual (A i) θ p⟫_ℝ

theorem velocity (θ : ℝ) (p : E I × E I) (v : E I) :
    (posterior μ A p.1).ex (fun i => ⟪v,residual (A i) θ p⟫_ℝ) =
      ⟪v,vel θ p⟫_ℝ - sin θ*⟪v,applyM (bias μ A p.1) p.2⟫_ℝ := by
  have eq (i : Λ) : ⟪v,residual (A i) θ p⟫_ℝ =
      ⟪v,vel θ p⟫_ℝ - sin θ*⟪v,applyM (A i-1) p.2⟫_ℝ := by
    rw [residual,vel,apply_sub,apply_one]
    simp only [inner_sub_right,real_inner_smul_right]
    ring
  simp only [eq,Law.ex_sub,Law.ex_const,Law.ex_const_mul,bias_dot]

theorem time_weight {K h : ℝ} (kp : 0 < K) (hp : 0 ≤ h) (step : h ≤ 1/K^10) :
    h^2*K^5 ≤ h/K^5 := by
  rw [le_div_iff₀ (by positivity)] at step ⊢
  linarith only [mul_le_mul_of_nonneg_right step hp]

omit [DecidableEq I] in
theorem weighted_velocity {K h : ℝ} (kp : 0 < K) (hp : 0 ≤ h) (θ : ℝ)
    (x y : E I) :
    sin h * sin θ * ⟪x,y⟫_ℝ ≤ h*(‖x‖^2/K^15 + K^15*‖y‖^2) := by
  have sh : |sin h| ≤ h := abs_sin_le_abs.trans (abs_of_nonneg hp).le
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul]
  apply (mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one θ) |>.trans sh)
    (abs_real_inner_le_norm x y) (abs_nonneg _) hp).trans
  apply mul_le_mul_of_nonneg_left _ hp
  rw [←sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (‖x‖-K^15*‖y‖),sq_nonneg ‖x‖,sq_nonneg (K^15*‖y‖)]

end Flow

end BabaiDiameter.LogLog.Gauss
