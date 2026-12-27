import BabaiDiameter.Radial.Prefix

/-! Testing a covariance against rank one matrices and compressions. -/
set_option autoImplicit false
namespace BabaiDiameter.Radial
open Matrix
open scoped ComplexOrder
variable {I α : Type*} [Fintype I] {A P : Matrix I I ℂ}

theorem hs_outer (h : A.IsHermitian) (u : I → ℂ) : hs A (outer u) = dot u (A *ᵥ u) := by
  rw [hs,h.eq,outer,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dot]

theorem dot_sq (u v : I → ℂ) : dot u v ^ 2 ≤ hs (outer v) (outer u) := by
  rw [hs_outer (outer_pos _).isHermitian,outer,dot,dot,vecMulVec_mulVec,
    op_smul_eq_smul,dotProduct_smul,smul_eq_mul,star_dotProduct v u,
    mul_comm (star _),RCLike.star_def,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

theorem compressed_test (h : A.IsHermitian) (hp : P.IsHermitian) (u : I → ℂ) :
    hs A (outer (P *ᵥ u)) ≤ (P*A*P).opNorm * l2Norm u^2 := by
  rw [hs_outer h,show dot (P *ᵥ u) (A *ᵥ P *ᵥ u) = dot u (Pᴴ *ᵥ A *ᵥ P *ᵥ u) by
    rw [dot_adjoint Pᴴ,conjTranspose_conjTranspose]]
  rw [hp.eq,mulVec_mulVec,mulVec_mulVec]
  refine (le_abs_self _).trans ((dot_abs _ _).trans ?_)
  rw [sq,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (l2Norm_mulVec_le _ _) (l2Norm_nonneg _)

theorem directional [DecidableEq I] (μ : Law α) {f : α → I → ℂ}
    (h : A.IsHermitian) (hp : P.IsHermitian) {C : ℝ} (cp : 0 ≤ C)
    (le : ∀ M : Matrix I I ℂ, energy μ (fun x => M *ᵥ f x) ≤ C*hs A (Mᴴ*M))
    (u : I → ℂ) :
    (μ.ex fun x => dot u (P *ᵥ f x)^2) ≤ C*((P*A*P).opNorm * l2Norm u^2) := by
  obtain ⟨M,hm⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp (outer_pos (P *ᵥ u))
  refine le_trans ?_ ((le M).trans (mul_le_mul_of_nonneg_left
    (hm ▸ compressed_test h hp u) cp))
  apply μ.ex_mono
  intro x
  rw [dot_adjoint,hp.eq,← outer_test,← hm]
  exact dot_sq _ _

end BabaiDiameter.Radial
