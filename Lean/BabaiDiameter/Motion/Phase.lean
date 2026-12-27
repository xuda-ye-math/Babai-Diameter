import BabaiDiameter.Motion.Speed

/-! A coefficient close to one supplies a phase of small movement. -/
set_option autoImplicit false
namespace BabaiDiameter.Motion
open Matrix HS
open scoped ComplexConjugate
variable {I : Type*} [Fintype I] {B A : Matrix I I ℂ}

theorem align (z : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ c * z = (‖z‖:ℂ) := by
  by_cases h : z = 0
  · exact ⟨1,by simp,by simp [h]⟩
  refine ⟨conj z / (‖z‖:ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      div_self (norm_ne_zero_iff.mpr h)]
  · rw [div_mul_eq_mul_div,Complex.conj_mul',sq,mul_div_cancel_right₀]
    exact_mod_cast norm_ne_zero_iff.mpr h

theorem rescale (b : 0 < B.frobeniusNorm) :
    ∃ D : Matrix I I ℂ, D.frobeniusNorm = 1 ∧ B = (B.frobeniusNorm : ℂ) • D := by
  refine ⟨(B.frobeniusNorm:ℂ)⁻¹ • B,?_,?_⟩
  · rw [frobeniusNorm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos b,
      inv_mul_cancel₀ b.ne']
  · rw [smul_inv_smul₀]
    exact_mod_cast b.ne'

theorem speed_scale (r c : ℂ) : speed (r • B) A c = ‖r‖ * speed B A c := by
  rw [speed,Matrix.mul_smul,smul_comm c r,← smul_sub,frobeniusNorm_smul,speed]

variable [DecidableEq I]
theorem phase_speed (unit : B.frobeniusNorm = 1) (u : A ∈ unitaryGroup I ℂ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ speed B A c ^2 = 2 - 2*‖pair B (A*B)‖ := by
  obtain ⟨c,hc,eq⟩ := align (pair (A*B) B)
  refine ⟨c,hc,?_⟩
  have d : dot (A*B) (c • B) = ‖pair B (A*B)‖ := by
    rw [dot,pair,Matrix.mul_smul,trace_smul,smul_eq_mul]
    change (c * pair (A*B) B).re = _
    rw [eq,Complex.ofReal_re,pair_swap,Complex.norm_conj]
  rw [speed,HS.sub_sq,isometry u,frobeniusNorm_smul,unit,hc,d]
  ring

end BabaiDiameter.Motion
