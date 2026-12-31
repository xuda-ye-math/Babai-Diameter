import BabaiDiameter.LogLog.BridgeAverageFinite

/-! Bound the trace of the exceptional spectral projection by testing its normalized state. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Matrix Real
open scoped ComplexOrder MatrixOrder Classical

namespace Averaging
variable {I X : Type} [Fintype I] [DecidableEq I]

theorem slice {T : Matrix I I ℂ} (hT : T.IsHermitian)
    (upper : T ≤ (4:ℝ) • (1:Matrix I I ℂ)) {θ : ℝ} (tp : 0 < θ) :
    ∃ P : Matrix I I ℂ, IsStarProjection P ∧ 2*θ*P.trace.re ≤ (P*T).trace.re ∧
      T ≤ (2*θ) • (1:Matrix I I ℂ) + (4:ℝ) • P := by
  let f := fun t : ℝ => if 2*θ < t then (1:ℝ) else 0
  have a := hT.isDiagonalization
  have b := a.cfc f
  refine ⟨cfc f T, b.isProjection_iff.mpr ?_,?_,?_⟩
  · intro i
    unfold f
    split <;> simp
  · change 2*θ*RCLike.re (cfc f T).trace ≤ RCLike.re (cfc f T*T).trace
    rw [b.re_trace_eq,(b.mul a).re_trace_eq,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold f
    split <;> linarith
  · apply (a.le_iff ((isDiagonalization_smul_one a.1 (2*θ)).add (b.smul 4))).mpr
    intro i
    have hi := a.le_smul_one_iff.mp upper i
    unfold f
    split <;> linarith

theorem exceptional {T : Matrix I I ℂ} (hT : T.IsHermitian)
    (upper : T ≤ (4:ℝ) • (1:Matrix I I ℂ)) {θ ν : ℝ} (tp : 0 < θ) (vp : 0 < ν)
    (low : ∀ ρ ∈ allowed I ν, (ρ*T).trace.re < θ) :
    ∃ Z : Matrix I I ℂ, 0 ≤ Z ∧ Z.trace.re ≤ 4*ν ∧
      T ≤ (2*θ) • (1:Matrix I I ℂ) + Z := by
  obtain ⟨P,pp,tr,bnd⟩ := slice hT upper tp
  have small : P.trace.re < ν := by
    by_contra! h
    have eq : P.trace = (P.trace.re:ℂ) := by rw [pp.trace_eq_rank]; simp
    have test := low _ (normalize pp eq vp h)
    rw [Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul,
      inv_mul_lt_iff₀ (vp.trans_le h)] at test
    linarith only [tr,test,mul_pos tp (vp.trans_le h)]
  refine ⟨(4:ℝ) • P, smul_nonneg (by norm_num) pp.nonneg,?_, bnd⟩
  rw [trace_smul,Complex.smul_re,smul_eq_mul]
  linarith only [small]

end Averaging

end BabaiDiameter.LogLog.Bridge
