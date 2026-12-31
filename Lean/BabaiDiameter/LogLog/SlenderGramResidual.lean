import BabaiDiameter.LogLog.SlenderGramKernel

/-! The commutator bounds the residual of each weighted phase vector. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real
open scoped ComplexOrder MatrixOrder

namespace Slender
variable {I : Type} [Fintype I] [DecidableEq I] {P H ρ : Matrix I I ℂ}

theorem stationary (hp : IsStarProjection P) (u : I → ℂ) (i : I) :
    phase P u i = weight P i ⬝ᵥ (diagonal u*P).row i := by
  have a : ∑ j, P i j * P j i = P i i := congrFun₂ hp.mul_self i i
  simp only [dotProduct,row_apply,diagonal_mul,weight]
  calc
    _ = (s P i)⁻¹ * u i * (P i i) := by
      rw [←s_mul hp.posSemidef]
      unfold phase
      by_cases h : s P i = 0
      · simp [h]
      field_simp
    _ = _ := by
      rw [←a,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

theorem transported (hp : IsStarProjection P) (u : I → ℂ) (i : I) :
    (kernel P *ᵥ phase P u) i = weight P i ⬝ᵥ (P*diagonal u).row i := by
  simp only [mulVec_apply,dotProduct,row_apply,entry,phase,weight,mul_diagonal]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : s P j = 0
  · simp [h,zero_row hp j i h]
  field_simp

theorem residual (hp : IsStarProjection P) (u : I → ℂ) :
    l2Norm (phase P u - kernel P *ᵥ phase P u) ≤
      (diagonal u*P-P*diagonal u).frobeniusNorm := by
  apply le_of_sq_le_sq _ (frobeniusNorm_nonneg _)
  rw [l2Norm_sq,frobeniusNorm_sq]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : (phase P u - kernel P *ᵥ phase P u) i =
      weight P i ⬝ᵥ (diagonal u*P-P*diagonal u).row i := by
    rw [Pi.sub_apply,stationary hp,transported hp,←dotProduct_sub]
    rfl
  rw [e]
  have h := (norm_dotProduct_le (weight P i) ((diagonal u*P-P*diagonal u).row i)).trans
    (mul_le_of_le_one_left (l2Norm_nonneg _) (weight_cost hp i))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (l2Norm_sq _)

theorem low_space (hp : IsStarProjection P) :
    ∃ E : Matrix I I ℂ, (E.rank:ℝ) ≤ 2*P.rank ∧ ∀ u : I → ℂ,
      l2Norm (phase P u-E *ᵥ phase P u) ≤ 2*(diagonal u*P-P*diagonal u).frobeniusNorm := by
  obtain ⟨E,rank,bound⟩ := cutoff (positive hp)
  rw [total hp] at rank
  exact ⟨E,rank,fun u => (bound _).trans <| mul_le_mul_of_nonneg_left (residual hp u)
    (by norm_num)⟩

end Slender

end BabaiDiameter.LogLog.Packing
