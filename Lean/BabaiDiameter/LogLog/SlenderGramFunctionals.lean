import BabaiDiameter.LogLog.SlenderGramResidual

/-! Rows representing the state coefficients on weighted phase vectors. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real
open scoped ComplexOrder MatrixOrder

namespace Slender
variable {I : Type} [Fintype I] [DecidableEq I] {P H ρ : Matrix I I ℂ}

def probe (P ρ : Matrix I I ℂ) (u : I → ℂ) (i : I) := ρ i i / s P i * star (u i)

theorem mute (hp : IsStarProjection P) (st : Quantum.State ρ) (supp : P*ρ=ρ)
    (i : I) (h : s P i = 0) : ρ i i = 0 := by
  have c := domination hp st supp i
  rw [zero_s hp.posSemidef i h,mul_zero] at c
  rw [diag_real st.1,(pn st.1 i).antisymm' c,Complex.ofReal_zero]

theorem probe_cost (hp : IsStarProjection P) (st : Quantum.State ρ) (supp : P*ρ=ρ)
    (u : I → ℂ) (unit : ∀ i, ‖u i‖ = 1) : l2Norm (probe P ρ u) ≤ √ρ.opNorm := by
  apply Real.le_sqrt_of_sq_le
  have t : ∑ i, p ρ i = 1 := (sum_p ρ).trans st.re
  rw [l2Norm_sq]
  calc
    _ ≤ ∑ i, ρ.opNorm * p ρ i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have q := pn st.1 i
      have m : ‖ρ i i‖ = p ρ i := by
        rw [diag_real st.1,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg q]
      rw [probe,norm_mul,norm_star,unit,mul_one,norm_div,m,norm_s,div_pow,
        sq_sqrt (pn hp.posSemidef i)]
      rcases (pn hp.posSemidef i).eq_or_lt with z|pos
      · rw [←z,div_zero]
        exact mul_nonneg (opNorm_nonneg _) q
      rw [div_le_iff₀ pos,sq,mul_right_comm ρ.opNorm]
      exact mul_le_mul_of_nonneg_right (domination hp st supp i) q
    _ = ρ.opNorm := by rw [←Finset.mul_sum,t,mul_one]

theorem evaluate (hp : IsStarProjection P) (st : Quantum.State ρ) (supp : P*ρ=ρ)
    (u v : I → ℂ) : probe P ρ u ⬝ᵥ phase P v = trace (ρ*((diagonal u)ᴴ*diagonal v)) := by
  rw [trace,← Matrix.mul_assoc,dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply,mul_diagonal,Matrix.mul_apply]
  rw [Finset.sum_eq_single i]
  · rw [conjTranspose_apply,diagonal_apply_eq,probe,phase]
    by_cases h : s P i = 0
    · simp [mute hp st supp i h]
    field_simp
  · intro j _ h
    simp [conjTranspose_apply,Ne.symm h]
  · simp

end Slender

end BabaiDiameter.LogLog.Packing
