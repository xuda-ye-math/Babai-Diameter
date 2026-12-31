import BabaiDiameter.LogLog.GaussFlowBias

/-! Summing the one-step estimate against the prior bounds the entropy increment. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss

open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

variable {Λ : Type} [Fintype Λ] (μ : Law Λ) (A : Λ → Matrix I I ℂ)

namespace Flow
namespace Setup
variable {A : Λ → Matrix I I ℂ} {K : ℝ} (s : Setup A K)
include s

theorem toll_bound
    (small : obs μ A (fun z => (bias μ A z).frobeniusNorm^2) ≤ (Fintype.card I:ℝ)/K^18)
    {h : ℝ} (hp : 0 ≤ h) :
    μ.ex (fun i => ∫ p, toll μ A K h p ∂pair (A i)) ≤ h*(8*Fintype.card I/K^3) := by
  have kp := s.Kp
  simp_rw [toll_eval]
  rw [Law.ex_const_mul,Law.ex_add,Law.ex_const_mul,Law.ex_const_mul,Law.ex_const_mul]
  apply mul_le_mul_of_nonneg_left _ hp
  apply (add_le_add (mul_le_mul_of_nonneg_left (μ.ex_le_const s.size_bound)
      (by positivity : 0 ≤ 6/K^5))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left small (by norm_num : (0:ℝ) ≤ 2))
      (pow_nonneg kp.le 15))).trans
  exact le_of_eq (by field_simp; ring)

theorem increment
    (small : obs μ A (fun z => (bias μ A z).frobeniusNorm^2) ≤ (Fintype.card I:ℝ)/K^18)
    (θ : ℝ) {h : ℝ} (hp : 0 ≤ h) (step : h ≤ 1/K^10) :
    objective μ A θ - objective μ A (θ-h) ≤ h*(8*Fintype.card I/K^3) :=
  (s.gain μ θ h).trans
    ((posterior_compare μ A s.pd (offset μ A θ h) (toll μ A K h)
      (fun i => (s.offset_item μ θ h i).1) (fun i => toll_int μ A (A i) K h)
      (s.one_step μ θ hp step)).trans (s.toll_bound μ small hp))

end Setup
end Flow

end BabaiDiameter.LogLog.Gauss
