import BabaiDiameter.LogLog.SlenderGramDiagonal

/-! The normalized Schur square has trace equal to the rank of the projection. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real
open scoped ComplexOrder MatrixOrder

namespace Slender
variable {I : Type} [Fintype I] [DecidableEq I] {P H ρ : Matrix I I ℂ}

def kernel (P : Matrix I I ℂ) : Matrix I I ℂ :=
  let D := diagonal fun i => (s P i)⁻¹
  D * hadamard P Pᵀ * Dᴴ

theorem positive (hp : IsStarProjection P) : (kernel P).PosSemidef :=
  (hp.posSemidef.hadamard hp.posSemidef.transpose).mul_mul_conjTranspose_same _

theorem entry (P : Matrix I I ℂ) (i j : I) :
    kernel P i j = (s P i)⁻¹ * (P i j * P j i) * (s P j)⁻¹ := by
  let D := diagonal fun i => (s P i)⁻¹
  have h : Dᴴ = D := by
    ext i j
    by_cases a : i = j
    · subst j
      simp [D,s]
    simp [D,a,Ne.symm a]
  change (D*hadamard P Pᵀ*Dᴴ) i j = _
  rw [h,mul_diagonal,diagonal_mul,hadamard_apply,transpose_apply]

theorem diag (hp : IsStarProjection P) (i : I) : kernel P i i = P i i := by
  rw [entry,←s_mul hp.posSemidef]
  by_cases h : s P i = 0
  · simp [h]
  field_simp

theorem total (hp : IsStarProjection P) : (kernel P).trace.re = (P.rank:ℝ) := by
  have t : (kernel P).trace = P.trace :=
    Finset.sum_congr rfl (fun i _ => diag hp i)
  rw [t,hp.trace_eq_rank]
  simp

def phase (P : Matrix I I ℂ) (u : I → ℂ) (i : I) := s P i * u i

def weight (P : Matrix I I ℂ) (i j : I) := (s P i)⁻¹ * P j i

omit [DecidableEq I] in
theorem weight_cost (hp : IsStarProjection P) (i : I) : l2Norm (weight P i) ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  have m (j : I) : ‖P j i‖ = ‖P i j‖ := by
    rw [←hp.posSemidef.isHermitian.apply j i,norm_star]
  rw [l2Norm_sq,one_pow]
  simp only [weight,norm_mul,mul_pow,m,←Finset.mul_sum,row_norm hp,norm_inv,norm_s,inv_pow,
    sq_sqrt (pn hp.posSemidef i)]
  by_cases h : p P i = 0
  · simp [h]
  rw [inv_mul_cancel₀ h]

end Slender

end BabaiDiameter.LogLog.Packing
