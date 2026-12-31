import BabaiDiameter.LogLog.SegmentSquare

/-! Testing all scalar phases detects an absolute coefficient gap. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge.Segment
open Matrix Real Finset
open scoped Classical ComplexOrder MatrixOrder commutatorElement

namespace Rich

open Squares

theorem align (z : ℂ) : ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ (star ξ*z).re = ‖z‖ := by
  by_cases h : z = 0
  · exact ⟨1,norm_one,by rw [h,mul_zero,norm_zero,Complex.zero_re]⟩
  refine ⟨z/(‖z‖:ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]
  · rw [Complex.star_def,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,Complex.conj_mul',
      sq,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)),
      Complex.ofReal_re]

variable {I : Type} [Fintype I] [DecidableEq I] {A ρ : Matrix I I ℂ}

theorem cap (u : A ∈ unitaryGroup I ℂ) {ξ : ℂ} (h : ‖ξ‖ = 1) :
    quad (delta A ξ) ≤ (4:ℝ) • (1:Matrix I I ℂ) := by
  apply ((posSemidef_self_mul_conjTranspose (delta A ξ)).opNorm_le_iff_le_smul_one
    (by norm_num : (0:ℝ) ≤ 4)).mp
  rw [opNorm_self_mul_conjTranspose]
  exact (pow_le_pow_left₀ (opNorm_nonneg _) (op_delta u h) 2).trans_eq (by norm_num)

theorem expand (u : A ∈ unitaryGroup I ℂ) {ξ : ℂ} (h : ‖ξ‖ = 1) :
    quad (delta A ξ) = 1 - ξ • Aᴴ - star ξ • A + 1 := by
  have x : A*Aᴴ = 1 := mem_unitaryGroup_iff.mp u
  have p : star ξ*ξ = 1 := by rw [Complex.star_def,Complex.conj_mul',h]; norm_num
  rw [quad,delta,conjTranspose_sub,conjTranspose_smul,conjTranspose_one,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,x,Matrix.mul_smul,Matrix.mul_one,
    smul_sub,smul_smul,p,one_smul]
  abel

theorem gap (st : Quantum.State ρ) (u : A ∈ unitaryGroup I ℂ)
    (test : ∀ ξ : ℂ, ‖ξ‖ = 1 → 1/32 ≤ (ρ*quad (delta A ξ)).trace.re) :
    ‖(ρ*A).trace‖ ≤ 1-1/64 := by
  obtain ⟨ξ,h,eq⟩ := align (ρ*A).trace
  have t := test ξ h
  have rev : (ξ*(ρ*Aᴴ).trace).re = ‖(ρ*A).trace‖ := by
    rw [← eq,← show (star (ξ*(ρ*Aᴴ).trace)).re = (ξ*(ρ*Aᴴ).trace).re by
      rw [Complex.star_def,Complex.conj_re],star_mul',← trace_conjTranspose,
      conjTranspose_mul,st.1.isHermitian.eq,conjTranspose_conjTranspose,trace_mul_comm]
  rw [expand u h,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,
    Matrix.mul_smul,trace_add,trace_sub,trace_sub,trace_smul,trace_smul,smul_eq_mul,
    smul_eq_mul,Complex.add_re,Complex.sub_re,Complex.sub_re,rev,eq,st.re] at t
  linarith only [t]

end Rich
end BabaiDiameter.LogLog.Bridge.Segment
