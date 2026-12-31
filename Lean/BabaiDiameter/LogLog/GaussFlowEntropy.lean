import BabaiDiameter.LogLog.GaussFlowDensity

/-! The log likelihood is integrable and maximizes its observation under the matching mixture. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss

open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

variable {Λ : Type} [Fintype Λ] (μ : Law Λ) (A : Λ → Matrix I I ℂ)

namespace Flow

omit [DecidableEq I] in
theorem inner_int {X : Type} [MeasurableSpace X] {ν : Measure X} {f g : X → E I}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) : Integrable (fun z => ⟪f z,g z⟫_ℝ) ν :=
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun _ => norm_inner_le_norm _ _))

theorem ll_int (B T : Matrix I I ℂ) : Integrable (ll T) (law B) := by
  have h : MemLp id 2 (law B) := IsGaussian.memLp_two_id
  have t := inner_int h (h.continuousLinearMap_comp (Rotation.op (1-T⁻¹)))
  exact (t.div_const 2).sub (integrable_const _)

theorem log_int (B : Matrix I I ℂ) :
    Integrable (fun z => log (like μ A z)) (law B) := by
  apply (integrable_finsetSum Finset.univ (fun i _ => (ll_int B (A i)).abs)).mono'
    (continuous_log_like μ A).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun z => ?_
  let C := ∑ i, |ll (A i) z|
  have b (i) : |ll (A i) z| ≤ C :=
    Finset.single_le_sum (f := fun i => |ll (A i) z|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  change ‖log (like μ A z)‖ ≤ C
  rw [Real.norm_eq_abs,abs_le,le_log_iff_exp_le (like_pos _ _ _),
    log_le_iff_le_exp (like_pos _ _ _)]
  exact ⟨μ.const_le_ex (fun i => exp_le_exp.mpr (abs_le.mp (b i)).1),
    μ.ex_le_const (fun i => exp_le_exp.mpr (abs_le.mp (b i)).2)⟩

theorem one_int (pd : ∀ i, (A i).PosDef) :
    Integrable (like μ A) (stdGaussian (E I)) ∧
    (∫ z, like μ A z ∂stdGaussian (E I)) = 1 := by
  simpa [obs] using mixture μ A pd (fun _ => 1) (fun _ => integrable_const _)

theorem kl_point {u v : ℝ} (up : 0 < u) (vp : 0 < v) :
    u*log v + u ≤ u*log u + v := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos vp up)) up.le
  rw [log_div vp.ne' up.ne',mul_sub u (v/u),mul_div_cancel₀ _ up.ne'] at h
  linarith only [h]

theorem kl (pd : ∀ i, (A i).PosDef) {B : Λ → Matrix I I ℂ} (pdB : ∀ i, (B i).PosDef) :
    obs μ A (fun z => log (like μ B z)) ≤ obs μ A (fun z => log (like μ A z)) := by
  obtain ⟨ai,ae⟩ := one_int μ A pd
  obtain ⟨bi,be⟩ := one_int μ B pdB
  obtain ⟨fi,fe⟩ := mixture μ A pd _ (fun i => log_int μ B (A i))
  obtain ⟨gi,ge⟩ := mixture μ A pd _ (fun i => log_int μ A (A i))
  have h := integral_mono (fi.add ai) (gi.add bi) (fun z =>
    kl_point (like_pos μ A z) (like_pos μ B z))
  simp only [Pi.add_apply] at h
  rw [integral_add fi ai,integral_add gi bi,fe,ge,ae,be] at h
  exact le_of_add_le_add_right h

end Flow

end BabaiDiameter.LogLog.Gauss
