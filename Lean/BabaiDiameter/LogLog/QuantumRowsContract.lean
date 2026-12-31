import BabaiDiameter.LogLog.QuantumVectors

/-! Recover one row per spectral coordinate. A zero diagonal entry
causes no division cost because its weight vanishes. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker Classical

def phaseDistance {G : Type} [Fintype G] (μ : Law G) (x y : G → ℂ) : ℝ :=
  Real.sqrt (μ.ex (fun g => ‖x g-y g‖^2))

namespace RowGeometry

variable {G I J : Type} [Fintype I] [DecidableEq I] {ρ : Matrix I I ℂ}

def pullRows (ρ : Matrix I I ℂ) : Matrix I (I × I) ℂ :=
  of fun i s => if s.2 = i then ((ρ i i).re:ℂ)⁻¹ * star (ρ.sqrt i s.1) else 0

theorem pull_row (ρ : Matrix I I ℂ) (v : I × I → ℂ) (i : I) :
    (pullRows ρ *ᵥ v) i =
      ((ρ i i).re:ℂ)⁻¹ * (star (ρ.sqrt i) ⬝ᵥ (fun k => v (k,i))) := by
  rw [mulVec_apply,dotProduct,Fintype.sum_prod_type,dotProduct,Finset.mul_sum]
  simp only [row_apply,pullRows,of_apply,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,
    Pi.star_apply,mul_assoc]

theorem diag_sum (st : State ρ) (i : I) :
    star (ρ.sqrt i) ⬝ᵥ ρ.sqrt i = ((ρ i i).re:ℂ) := by
  have h : ρ.sqrt*ρ.sqrtᴴ = ρ := by rw [conjTranspose_sqrt,st.1.sqrt_mul_self]
  have d : ((ρ i i).re:ℂ) = ρ i i := by
    apply Complex.ext
    · rfl
    exact (Complex.nonneg_iff.mp st.1.diag_nonneg).2
  rw [d,← h,Matrix.mul_apply,dotProduct]
  refine sum_congr rfl fun k _ => ?_
  rw [h,Pi.star_apply,conjTranspose_apply,mul_comm]

theorem row_square (st : State ρ) (i : I) :
    l2Norm (star (ρ.sqrt i))^2 = (ρ i i).re := by
  have h := congrArg Complex.re (diag_sum st i)
  rw [dotProduct,Complex.re_sum,Complex.ofReal_re] at h
  rw [l2Norm_sq]
  refine Eq.trans (sum_congr rfl fun k _ => ?_) h
  rw [Pi.star_apply,norm_star,Complex.star_def,mul_comm,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem pull_action (st : State ρ) (a : I → ℂ) (i : I) (p : 0 < (ρ i i).re) :
    (pullRows ρ *ᵥ (diagonal a*CFC.sqrt ρ).vec) i = a i := by
  rw [pull_row]
  have e : (fun k => (diagonal a*CFC.sqrt ρ).vec (k,i)) = a i • ρ.sqrt i := by
    funext k
    exact diagonal_mul a ρ.sqrt i k
  rw [e,dotProduct_smul,diag_sum st,smul_eq_mul,mul_left_comm,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr p.ne'),mul_one]

theorem pull_bound (st : State ρ) (v : I × I → ℂ) (i : I) :
    (ρ i i).re*‖(pullRows ρ *ᵥ v) i‖^2 ≤ ∑ k, ‖v (k,i)‖^2 := by
  rcases (Complex.nonneg_iff.mp (st.1.diag_nonneg (i:=i))).1.eq_or_lt with h|p
  · rw [← h,zero_mul]
    exact sum_nonneg fun _ _ => sq_nonneg _
  rw [pull_row,norm_mul,norm_inv,Complex.norm_of_nonneg p.le,mul_pow]
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (norm_dotProduct_le (star (ρ.sqrt i)) (fun k => v (k,i))) 2
  rw [mul_pow,row_square st,l2Norm_sq] at h
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (sq_nonneg _)) p.le).trans_eq
  field_simp

theorem pull_cost [Fintype J] (st : State ρ) (X : Matrix (I × I) J ℂ) :
    ∑ i, (ρ i i).re * l2Norm ((pullRows ρ*X) i)^2 ≤ X.frobeniusNorm^2 := by
  rw [frobeniusNorm_sq,Fintype.sum_prod_type,sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [l2Norm_sq,Finset.mul_sum,sum_comm]
  exact sum_le_sum fun l _ => pull_bound st (fun s => X s l) i

end RowGeometry
end BabaiDiameter.LogLog.Quantum
