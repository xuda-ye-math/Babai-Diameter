import BabaiDiameter.LogLog.GaussFlowStep

/-! Evaluation of the coupled log difference using the centered residual. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss

open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

variable {Λ : Type} [Fintype Λ] (μ : Law Λ) (A : Λ → Matrix I I ℂ)

namespace Flow

theorem fst_lp (B : Matrix I I ℂ) : MemLp Prod.fst 2 (pair B) :=
  (show MemLp id 2 (law B) from IsGaussian.memLp_two_id).comp_measurePreserving
    measurePreserving_fst

theorem snd_lp (B : Matrix I I ℂ) : MemLp Prod.snd 2 (pair B) :=
  (show MemLp id 2 (stdGaussian (E I)) from IsGaussian.memLp_two_id).comp_measurePreserving
    measurePreserving_snd

theorem residual_lp (B : Matrix I I ℂ) (θ : ℝ) : MemLp (residual B θ) 2 (pair B) :=
  ((fst_lp B).const_smul (cos θ)).sub
    (((snd_lp B).continuousLinearMap_comp (Rotation.op B)).const_smul (sin θ))

theorem pos_mp {B : Matrix I I ℂ} (pd : B.PosDef) (θ : ℝ) :
    MeasurePreserving (pos θ) (pair B) (law (smooth B (sin θ) (cos θ))) :=
  ⟨(Rotation.combine (I:=I) (sin θ) (cos θ)).measurable,(rotate pd (sin_sq_add_cos_sq θ)).2⟩

theorem eval_log {B : Matrix I I ℂ} (pd : B.PosDef) (θ : ℝ) :
    (∫ p, log (like μ A (pos θ p)) ∂pair B) =
      ∫ z, log (like μ A z) ∂law (smooth B (sin θ) (cos θ)) := by
  rw [←(pos_mp pd θ).map_eq,integral_map (pos_mp pd θ).measurable.aemeasurable
    (continuous_log_like μ A).aestronglyMeasurable]

def objective (θ : ℝ) := obs μ (path A θ) (fun z => log (like μ (path A θ) z))

namespace Setup
variable {A : Λ → Matrix I I ℂ} {K : ℝ} (s : Setup A K)
include s

theorem offset_item (θ h : ℝ) (i : Λ) :
    Integrable (offset μ A θ h i) (pair (A i)) ∧
    (∫ p, offset μ A θ h i p ∂pair (A i)) =
      (∫ z, log (like μ (path A θ) z) ∂law (path A θ i)) -
      (∫ z, log (like μ (path A θ) z) ∂law (path A (θ-h) i)) := by
  have li (t : ℝ) : Integrable (fun p => log (like μ (path A θ) (pos t p))) (pair (A i)) :=
    (pos_mp (s.pd i) t).integrable_comp_of_integrable (log_int μ (path A θ) _)
  have sp := s.score_lp μ θ (path A θ i)
  have ri : Integrable (fun p =>
      ⟪score μ (path A θ) (pos θ p),residual (A i) θ p⟫_ℝ) (pair (A i)) :=
    inner_int (sp.comp_measurePreserving (pos_mp (s.pd i) θ)) (residual_lp _ _)
  have e : (∫ p, ⟪score μ (path A θ) (pos θ p),residual (A i) θ p⟫_ℝ ∂pair (A i)) = 0 :=
    regression (s.pd i) (sin_sq_add_cos_sq θ) _ (score_cont _ _).measurable sp
  refine ⟨((li θ).sub (li (θ-h))).sub (ri.const_mul _),?_⟩
  unfold offset
  have di : Integrable (fun p => log (like μ (path A θ) (pos θ p)) -
      log (like μ (path A θ) (pos (θ-h) p))) (pair (A i)) := (li θ).sub (li (θ-h))
  rw [integral_sub di (ri.const_mul _),integral_sub (li θ) (li (θ-h)),
    integral_const_mul,e,mul_zero,sub_zero,eval_log μ _ (s.pd i),eval_log μ _ (s.pd i)]
  rfl

theorem gain (θ h : ℝ) :
    objective μ A θ - objective μ A (θ-h) ≤
      μ.ex (fun i => ∫ p, offset μ A θ h i p ∂pair (A i)) := by
  simp_rw [(s.offset_item μ θ h _).2]
  rw [Law.ex_sub]
  exact sub_le_sub_left (kl μ _ (s.path_pd (θ-h)) (s.path_pd θ)) _

end Setup
end Flow

end BabaiDiameter.LogLog.Gauss
