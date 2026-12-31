import BabaiDiameter.LogLog.GaussBaseApply

/-! The two real coordinates in each complex direction both contribute one copy of the trace. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss
open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem standard_term (T : Matrix I I ℂ) (x : E I) :
    Integrable (fun z => ⟪x,z⟫_ℝ * ⟪x,applyM T z⟫_ℝ) (stdGaussian (E I)) ∧
    (∫ z, ⟪x,z⟫_ℝ * ⟪x,applyM T z⟫_ℝ ∂stdGaussian (E I)) = ⟪x,applyM T x⟫_ℝ := by
  have eq (z : E I) : ⟪x,applyM T z⟫_ℝ = ⟪applyM Tᴴ x,z⟫_ℝ := by
    rw [adjoint,conjTranspose_conjTranspose]
  simp only [eq]
  have h : MemLp id 2 (stdGaussian (E I)) := IsGaussian.memLp_two_id
  refine ⟨(h.const_inner (𝕜 := ℝ) x).integrable_mul (h.const_inner (applyM Tᴴ x)),?_⟩
  have e := covarianceBilin_apply h x (applyM Tᴴ x)
  simp only [id_eq,integral_id_stdGaussian,sub_zero,covarianceBilin_stdGaussian] at e
  rw [← e,real_inner_comm]
  rfl

private theorem split (x y : E I) :
    ⟪x,y⟫_ℝ = ∑ i, (⟪EuclideanSpace.single i (1:ℂ),x⟫_ℝ *
      ⟪EuclideanSpace.single i (1:ℂ),y⟫_ℝ + ⟪EuclideanSpace.single i Complex.I,x⟫_ℝ *
      ⟪EuclideanSpace.single i Complex.I,y⟫_ℝ) := by
  rw [real_part,PiLp.inner_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [real_part,EuclideanSpace.inner_single_left,RCLike.inner_apply,
    map_one,one_mul,Complex.conj_I,Complex.mul_re,Complex.neg_re,Complex.neg_im,
    Complex.conj_re,Complex.conj_im,Complex.I_re,Complex.I_im]
  ring

private theorem single (T : Matrix I I ℂ) (i : I) (a : ℂ) :
    (applyM T (EuclideanSpace.single i a)) i = T i i * a := by
  change (T *ᵥ Pi.single i a) i = _
  rw [mulVec_single]
  rfl

theorem standard_mean (T : Matrix I I ℂ) :
    (∫ z, ⟪z,applyM T z⟫_ℝ ∂stdGaussian (E I)) = 2*T.trace.re := by
  let x (i : I) := EuclideanSpace.single i (1:ℂ)
  let y (i : I) := EuclideanSpace.single i Complex.I
  have term (a : E I) := standard_term T a
  conv_lhs => arg 2; ext z; rw [split]
  rw [integral_finsetSum,trace,Complex.re_sum,Finset.mul_sum]
  case hf => exact fun i _ => (term (x i)).1.add (term (y i)).1
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_add (term (x i)).1 (term (y i)).1,(term _).2,(term _).2]
  simp only [x,y,real_part,EuclideanSpace.inner_single_left,single,map_one,one_mul,mul_one,
    Complex.conj_I,Complex.mul_re,Complex.neg_re,Complex.neg_im,
    Complex.I_re,Complex.I_im,Complex.mul_im,diag_apply]
  ring

theorem mean {A : Matrix I I ℂ} (pd : A.PosDef) (T : Matrix I I ℂ) :
    (∫ z, ⟪z,applyM T z⟫_ℝ ∂law A) = 2*(T*A).trace.re := by
  rw [law,integral_map (by fun_prop) (by fun_prop)]
  simp_rw [adjoint (CFC.sqrt A),sqrt_sa,← apply_mul,← mul_assoc]
  rw [standard_mean,trace_mul_cycle,CFC.sqrt_mul_sqrt_self A pd.posSemidef.nonneg,
    trace_mul_comm]

end BabaiDiameter.LogLog.Gauss
