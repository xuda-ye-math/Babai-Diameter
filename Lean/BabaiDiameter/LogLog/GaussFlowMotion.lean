import BabaiDiameter.LogLog.GaussFlowScore

/-! Two-point estimates for the sine and cosine coupling. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss

open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

variable {Λ : Type} [Fintype Λ] (μ : Law Λ) (A : Λ → Matrix I I ℂ)

namespace Flow
omit [DecidableEq I]

def pos (θ : ℝ) (p : E I × E I) := mix (sin θ) (cos θ) p

def vel (θ : ℝ) (p : E I × E I) := cos θ • p.1-sin θ • p.2

def size (p : E I × E I) := ‖p.1‖^2+‖p.2‖^2

theorem size_nonneg (p : E I × E I) : 0 ≤ size p := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem motion (θ h : ℝ) (p : E I × E I) :
    pos θ p - pos (θ-h) p = (1-cos h) • pos θ p + sin h • vel θ p := by
  unfold pos mix vel
  rw [sin_sub,cos_sub]
  module

theorem trig (h : ℝ) : 1-cos h ≤ h^2 := by
  have s := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs (x := h/2)) 2
  rw [sq_abs,sq_abs] at s
  have t := cos_two_mul' (h/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at t
  linarith only [s,t,sin_sq_add_cos_sq (h/2),sq_nonneg h]

theorem mix_sq {a b h : ℝ} (ha : |a| ≤ h) (hb : |b| ≤ h) (p : E I × E I) :
    ‖mix a b p‖^2 ≤ 2*h^2*size p := by
  have len : ‖mix a b p‖ ≤ h*(‖p.1‖+‖p.2‖) := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  apply (pow_le_pow_left₀ (norm_nonneg _) len 2).trans
  rw [mul_pow,size,mul_comm (2:ℝ) (h^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg (‖p.1‖-‖p.2‖)]) (sq_nonneg _)

theorem pos_sq (θ : ℝ) (p : E I × E I) : ‖pos θ p‖^2 ≤ 2*size p := by
  simpa only [pos,one_pow,mul_one] using mix_sq (abs_sin_le_one θ) (abs_cos_le_one θ) p

theorem diff_sq (θ : ℝ) {h : ℝ} (hp : 0 ≤ h) (p : E I × E I) :
    ‖pos θ p-pos (θ-h) p‖^2 ≤ 2*h^2*size p := by
  have hs := abs_sin_sub_sin_le θ (θ-h)
  have hc := abs_cos_sub_cos_le θ (θ-h)
  rw [sub_sub_cancel,abs_of_nonneg hp] at hs hc
  have e : pos θ p-pos (θ-h) p = mix (sin θ-sin (θ-h)) (cos θ-cos (θ-h)) p := by
    unfold pos mix
    module
  rw [e]
  exact mix_sq hs hc _

end Flow

end BabaiDiameter.LogLog.Gauss
