import BabaiDiameter.LogLog.Segment
import BabaiDiameter.LogLog.PackingConjBasis

/-! A spectral cutoff controls the tail of approximate fixed vectors by the residual. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real
open scoped ComplexOrder MatrixOrder

namespace Slender
variable {I : Type} [Fintype I] [DecidableEq I] {P H ρ : Matrix I I ℂ}

theorem cutoff (hp : H.PosSemidef) :
    ∃ E : Matrix I I ℂ, (E.rank:ℝ) ≤ 2*H.trace.re ∧
      ∀ v : I → ℂ, l2Norm (v-E *ᵥ v) ≤ 2*l2Norm (v-H *ᵥ v) := by
  let a := fun t : ℝ => if t < 1/2 then (0:ℝ) else 1
  let b := fun t : ℝ => if t < 1/2 then (1-t)⁻¹ else 0
  have d := hp.isHermitian.isDiagonalization
  have e := d.cfc a
  have k := d.cfc b
  have p := isDiagonalization_one d.1
  have ep : IsStarProjection (cfc a H) := by
    apply e.isProjection_iff.mpr
    intro i
    unfold a
    split <;> simp
  have bound : (cfc b H).opNorm ≤ 2 := by
    apply (k.opNorm_le_iff (by norm_num)).mpr
    intro i
    unfold b
    split
    · have h : 0 < 1-hp.isHermitian.eigenvalues i := by linarith
      rw [abs_of_pos (inv_pos.mpr h),inv_le_iff_one_le_mul₀ h]
      linarith
    simp
  have fac : 1-cfc a H = cfc b H*(1-H) := by
    have c := (k.mul (p.sub d)).congr (e := fun i => 1-a (hp.isHermitian.eigenvalues i)) (by
      intro i
      unfold a b
      split
      · rw [inv_mul_cancel₀ (by linarith),sub_zero]
      simp)
    exact (p.sub e).eq.trans c.eq.symm
  refine ⟨cfc a H,?_,?_⟩
  · have t : (cfc a H).trace.re = ((cfc a H).rank : ℝ) := by rw [ep.trace_eq_rank]; simp
    rw [←t]
    change RCLike.re (cfc a H).trace ≤ 2*RCLike.re H.trace
    rw [e.re_trace_eq,d.re_trace_eq,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have nn := d.posSemidef_iff.mp hp i
    unfold a
    split <;> linarith
  · intro v
    have h := l2Norm_mulVec_le (cfc b H) ((1-H) *ᵥ v)
    have j := h.trans (mul_le_mul_of_nonneg_right bound (l2Norm_nonneg _))
    rw [mulVec_mulVec,←fac,Matrix.sub_mulVec,one_mulVec,Matrix.sub_mulVec,one_mulVec] at j
    exact j

end Slender

end BabaiDiameter.LogLog.Packing
