import BabaiDiameter.LogLog.GaussFlowTangent

/-! Posterior score and uniform square integrability under the rotated component laws. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss

open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

variable {Λ : Type} [Fintype Λ] (μ : Law Λ) (A : Λ → Matrix I I ℂ)

namespace Flow

def score (x : E I) :=
  ∑ i, (posterior μ A x).mass i • applyM (1-(A i)⁻¹) x

theorem score_cont : Continuous (score μ A) :=
  continuous_finsetSum _ (fun i _ => (continuous_post_mass _ _ i).smul (continuous_applyM _))

theorem score_dot (x y : E I) :
    ⟪score μ A x,y⟫_ℝ =
      (posterior μ A x).ex (fun i => ⟪applyM (1-(A i)⁻¹) x,y⟫_ℝ) := by
  simp only [score,sum_inner,real_inner_smul_left,Law.ex_eq_sum_mass]

def bias (z : E I) := ∑ i, (posterior μ A z).mass i • (A i-1)

theorem bias_apply (z n : E I) :
    applyM (bias μ A z) n = ∑ i, (posterior μ A z).mass i • applyM (A i-1) n := by
  change ((toLpLin 2 2) (bias μ A z)) n =
    ∑ i, (posterior μ A z).mass i • ((toLpLin 2 2) (A i-1)) n
  rw [bias,map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [toLpLin_apply,toLpLin_apply,smul_mulVec]
  rfl

theorem bias_dot (z n v : E I) :
    (posterior μ A z).ex (fun i => ⟪v,applyM (A i-1) n⟫_ℝ) =
      ⟪v,applyM (bias μ A z) n⟫_ℝ := by
  simp only [bias_apply,inner_sum,real_inner_smul_right,Law.ex_eq_sum_mass]

namespace Setup
variable {A : Λ → Matrix I I ℂ} {K : ℝ} (s : Setup A K)
include s

theorem score_norm (θ : ℝ) (x : E I) : ‖score μ (path A θ) x‖ ≤ K^5*‖x‖ := by
  let ν := posterior μ (path A θ) x
  have h (i : Λ) : ‖applyM (1-(path A θ i)⁻¹) x‖ ≤ K^5*‖x‖ :=
    (op_bound _ _).trans (mul_le_mul_of_nonneg_right (s.cap θ i) (norm_nonneg _))
  apply (norm_sum_le _ _).trans
  simp only [norm_smul,Real.norm_of_nonneg (Law.mass_nonneg _ _)]
  rw [←Law.ex_eq_sum_mass]
  exact ν.ex_le_const h

theorem score_lp (θ : ℝ) (B : Matrix I I ℂ) :
    MemLp (score μ (path A θ)) 2 (law B) :=
  (show MemLp id 2 (law B) from IsGaussian.memLp_two_id).of_le_mul
    (score_cont _ _).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => s.score_norm μ θ x))

theorem log_diff (θ : ℝ) (x y : E I) :
    log (like μ (path A θ) x)-log (like μ (path A θ) y) ≤
      ⟪score μ (path A θ) x,x-y⟫_ℝ + K^5*‖x-y‖^2 := by
  apply (tangent _ _ _ _).trans
  apply ((posterior μ (path A θ) x).ex_mono
    (fun i => ll_bound (s.path_pd θ i) (s.cap θ i) x y)).trans
  rw [Law.ex_add,Law.ex_const,score_dot]

end Setup
end Flow

end BabaiDiameter.LogLog.Gauss
