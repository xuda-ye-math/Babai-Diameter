import BabaiDiameter.LogLog.GaussGainTail

/-! Expected Gaussian log densities against one or two reference precisions. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss.Gain
open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

variable {A T : Matrix I I ℂ}

theorem ll_mean (pd : A.PosDef) (B : Matrix I I ℂ) :
    (∫ z, ll B z ∂law A) = ((1 - B⁻¹) * A).trace.re - log B.det.re := by
  have h : MemLp id 2 (law A) := IsGaussian.memLp_two_id
  have t := Flow.inner_int h (h.continuousLinearMap_comp (Rotation.op (1-B⁻¹)))
  have hi : Integrable (fun z => ⟪z,applyM (1-B⁻¹) z⟫_ℝ / 2) (law A) := t.div_const 2
  unfold ll
  rw [integral_sub hi (integrable_const _), integral_div, Gauss.mean pd,integral_const,
    probReal_univ,one_smul]
  ring

theorem own_mean (pd : A.PosDef) :
    (∫ z, ll A z ∂law A) = Quantum.cost A 1 := by
  rw [ll_mean pd,sub_mul,one_mul,Matrix.nonsing_inv_mul A
    ((Matrix.isUnit_iff_isUnit_det A).mp pd.isUnit),cost_one]

theorem reference_mean (pd : A.PosDef) (tp : T.PosDef) :
    (∫ z, ll T⁻¹ z ∂law A) = Quantum.cost A 1 - Quantum.cost A T := by
  have det : log T⁻¹.det.re = - log T.det.re := by
    have h : (T.det.re:ℂ) = T.det := Complex.ext rfl (Complex.pos_iff.mp tp.det_pos).2
    rw [det_nonsing_inv,Ring.inverse_eq_inv,←h,←Complex.ofReal_inv,Complex.ofReal_re,
      Complex.ofReal_re,Real.log_inv]
  rw [ll_mean pd,det,Matrix.nonsing_inv_nonsing_inv T
    ((Matrix.isUnit_iff_isUnit_det T).mp tp.isUnit),sub_mul,one_mul,trace_sub,Complex.sub_re]
  simp only [Quantum.cost,one_mul,Matrix.det_one,Complex.one_re,Real.log_one]
  ring

def benefit (A T U : Matrix I I ℂ) (z : E I) : ℝ := ll T⁻¹ z + ll U⁻¹ z - ll A z

theorem benefit_int (A T U : Matrix I I ℂ) : Integrable (benefit A T U) (law A) :=
  ((Flow.ll_int A _).add (Flow.ll_int A _)).sub (Flow.ll_int A A)

theorem benefit_mean {U : Matrix I I ℂ} (pd : A.PosDef) (tp : T.PosDef) (up : U.PosDef) :
    (∫ z, benefit A T U z ∂law A) =
      Quantum.cost A 1 - Quantum.cost A T - Quantum.cost A U := by
  unfold benefit
  have add : Integrable (fun z => ll T⁻¹ z + ll U⁻¹ z) (law A) :=
    (Flow.ll_int A _).add (Flow.ll_int A _)
  rw [integral_sub add (Flow.ll_int A A),
    integral_add (Flow.ll_int A _) (Flow.ll_int A _),reference_mean pd tp,
    reference_mean pd up,own_mean pd]
  ring

end BabaiDiameter.LogLog.Gauss.Gain
