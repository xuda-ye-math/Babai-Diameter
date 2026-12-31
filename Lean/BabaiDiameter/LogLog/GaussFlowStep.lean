import BabaiDiameter.LogLog.GaussFlowResidual

/-! A one-step inequality with a second-order remainder and the posterior covariance error. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss

open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

variable {Λ : Type} [Fintype Λ] (μ : Law Λ) (A : Λ → Matrix I I ℂ)

namespace Flow

def toll (K h : ℝ) (p : E I × E I) :=
  h*(6/K^5*size p + K^15*‖applyM (bias μ A p.1) p.2‖^2)

namespace Setup
variable {A : Λ → Matrix I I ℂ} {K : ℝ} (s : Setup A K)
include s

theorem first_order (θ h : ℝ) (p : E I × E I) :
    (posterior μ A p.1).ex (fun i => offset μ A θ h i p) ≤
      (1-cos h)*⟪score μ (path A θ) (pos θ p),pos θ p⟫_ℝ +
      K^5*‖pos θ p-pos (θ-h) p‖^2 +
      sin h*sin θ*⟪score μ (path A θ) (pos θ p),applyM (bias μ A p.1) p.2⟫_ℝ := by
  unfold offset
  rw [Law.ex_sub,Law.ex_const,Law.ex_const_mul,velocity]
  have d := s.log_diff μ θ (pos θ p) (pos (θ-h) p)
  conv_rhs at d => lhs; rhs; rw [motion]
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right] at d
  linarith only [d]

theorem remainder (θ : ℝ) {h : ℝ} (hp : 0 ≤ h) (step : h ≤ 1/K^10)
    (p : E I × E I) :
    (1-cos h)*⟪score μ (path A θ) (pos θ p),pos θ p⟫_ℝ +
      K^5*‖pos θ p-pos (θ-h) p‖^2 ≤ 4*(h/K^5)*size p := by
  have kp := s.Kp
  have b := (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (s.score_norm μ θ (pos θ p)) (norm_nonneg (pos θ p)))
  have k : ⟪score μ (path A θ) (pos θ p),pos θ p⟫_ℝ ≤ K^5*(2*size p) := by
    rw [mul_assoc,←sq] at b
    exact b.trans (mul_le_mul_of_nonneg_left (pos_sq _ _) (by positivity))
  have c := (mul_le_mul_of_nonneg_left k (sub_nonneg.mpr (cos_le_one h))).trans
    (mul_le_mul_of_nonneg_right (trig h)
      (mul_nonneg (pow_nonneg kp.le 5) (mul_nonneg (by norm_num) (size_nonneg p))))
  have d := mul_le_mul_of_nonneg_left (diff_sq θ hp p) (pow_nonneg kp.le 5)
  have l := mul_le_mul_of_nonneg_right (time_weight kp hp step) (size_nonneg p)
  linarith only [c,d,l]

theorem score_sq (θ : ℝ) (p : E I × E I) :
    ‖score μ (path A θ) (pos θ p)‖^2/K^15 ≤ 2/K^5*size p := by
  have kp := s.Kp
  have b := pow_le_pow_left₀ (norm_nonneg _) (s.score_norm μ θ (pos θ p)) 2
  rw [mul_pow,←pow_mul] at b
  apply (div_le_div_of_nonneg_right (b.trans
    (mul_le_mul_of_nonneg_left (pos_sq θ p) (by positivity))) (by positivity : 0 ≤ K^15)).trans
  exact le_of_eq (by field_simp; ring)

theorem one_step (θ : ℝ) {h : ℝ} (hp : 0 ≤ h) (step : h ≤ 1/K^10)
    (p : E I × E I) :
    (posterior μ A p.1).ex (fun i => offset μ A θ h i p) ≤ toll μ A K h p := by
  apply (s.first_order μ θ h p).trans
  apply (add_le_add (s.remainder μ θ hp step p) (weighted_velocity s.Kp hp θ _ _)).trans
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (s.score_sq μ θ p) le_rfl) hp)).trans
  unfold toll
  exact le_of_eq (by ring)

end Setup
end Flow

end BabaiDiameter.LogLog.Gauss
