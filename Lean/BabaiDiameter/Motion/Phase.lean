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

end BabaiDiameter.Motion
