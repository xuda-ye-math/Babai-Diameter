import BabaiDiameter.Moments.Row
import BabaiDiameter.Moments.Slot
import BabaiDiameter.Radial.Potential

/-! A positive test for an observed direction, using only moments up to six. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
variable {α I : Type*} [Fintype I] {ν : Law (I → ℂ)} (μ : Law α)
  (u : α → I → ℂ) {w : I → ℂ} {τ : ℝ}

theorem log_quadratic {x : ℝ} (xp : 0 ≤ x) : x - x^2 ≤ log (1+x) := by
  apply le_trans _ (Radial.log_lower (by positivity))
  rw [le_div_iff₀ (by positivity)]
  linarith only [pow_nonneg xp 3]

namespace Design
variable (h : Design ν)
include h

theorem row_direction (hw : l2Norm w = 1) :
    (ν.ex fun g => row μ u g * ‖g ⬝ᵥ w‖^2) = mass μ u + capture μ u w := by
  unfold row
  simp only [← μ.ex_mul_const]
  rw [Law.ex_comm]
  simp only [h.mixed_sq,hw,one_pow,mul_one,Law.ex_add,mass,capture]

theorem row_six (hw : l2Norm w = 1) :
    (ν.ex fun g => row μ u g * ‖g ⬝ᵥ w‖^4) ≤ 6 * mass μ u := by
  unfold row mass
  simp only [← μ.ex_mul_const]
  rw [Law.ex_comm,← μ.ex_const_mul]
  exact μ.ex_mono fun _ => h.mixed_six _ hw

theorem test_mean {δ : ℝ} (hw : l2Norm w = 1) (tp : 0 ≤ τ)
    (cap : (1-δ)*mass μ u ≤ capture μ u w) :
    τ*(2-δ-6*τ)*mass μ u ≤
      ν.ex fun g => row μ u g * log (1+τ*‖g ⬝ᵥ w‖^2) := by
  have lower (g : I → ℂ) :
      τ*(row μ u g*‖g ⬝ᵥ w‖^2) - τ^2*(row μ u g*‖g ⬝ᵥ w‖^4) ≤
        row μ u g * log (1+τ*‖g ⬝ᵥ w‖^2) := by
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
      (log_quadratic (by positivity : 0 ≤ τ*‖g ⬝ᵥ w‖^2)) (row_nonneg μ u g))
  apply le_trans _ (ν.ex_mono lower)
  rw [Law.ex_sub,Law.ex_const_mul,Law.ex_const_mul,h.row_direction μ u hw]
  linarith only [mul_le_mul_of_nonneg_left (h.row_six μ u hw) (sq_nonneg τ),
    mul_le_mul_of_nonneg_left cap tp]

theorem weight_mean (hw : l2Norm w = 1) (tp : 0 ≤ τ) :
    (ν.ex fun g => row μ u g * (1+τ*‖g ⬝ᵥ w‖^2)) ≤ (1+2*τ)*mass μ u := by
  have eq (x y : ℝ) : x*(1+τ*y) = x + τ*(x*y) := by ring
  simp only [eq,Law.ex_add,Law.ex_const_mul,h.row_mean,h.row_direction μ u hw]
  have up := capture_le μ u w
  rw [hw,one_pow,mul_one] at up
  linarith only [mul_le_mul_of_nonneg_left up tp]

end Design
end BabaiDiameter.Moments
