import BabaiDiameter.HS.Pair

/-! Adjoint moves and perturbations of matrix-vector coefficients. -/
set_option autoImplicit false
namespace BabaiDiameter.HS
open Matrix
open scoped ComplexOrder
variable {I J : Type*} [Fintype I] [Fintype J] {A B C D : Matrix I J ℂ} {U V : Matrix I I ℂ}

theorem density (unit : A.frobeniusNorm = 1) : A*Aᴴ ∈ states I := by
  refine ⟨posSemidef_self_mul_conjTranspose _,?_⟩
  rw [trace_mul_comm,trace_conjTranspose_mul_self_eq_frobeniusNorm_sq,unit,one_pow,
    RCLike.ofReal_one]

theorem state_pair {G : Type*} (M : G → Matrix I I ℂ) (A : Matrix I J ℂ) (x : G) :
    coefficient M (A*Aᴴ) x = pair A (M x * A) :=
  state_factor_trace rfl _

theorem pair_adj (U : Matrix I I ℂ) (A B : Matrix I J ℂ) :
    pair (U*A) B = pair A (Uᴴ*B) := by
  simp only [pair,conjTranspose_mul,Matrix.mul_assoc]

theorem dot_adj (U : Matrix I I ℂ) (A B : Matrix I J ℂ) :
    dot (U*A) B = dot A (Uᴴ*B) := by rw [dot,dot,pair_adj]

theorem pair_delta :
    ‖pair A B - pair C D‖ ≤ (A-C).frobeniusNorm*B.frobeniusNorm +
      C.frobeniusNorm*(B-D).frobeniusNorm := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (pair C B) _).trans
  rw [← sub_pair,← pair_sub]
  exact add_le_add (pair_le _ _) (pair_le _ _)

theorem pair_lip (b : B.frobeniusNorm ≤ 1) (c : C.frobeniusNorm ≤ 1) :
    ‖pair A B - pair C D‖ ≤ (A-C).frobeniusNorm + (B-D).frobeniusNorm :=
  pair_delta.trans (add_le_add (mul_le_of_le_one_right (frobeniusNorm_nonneg _) b)
    (mul_le_of_le_one_left (frobeniusNorm_nonneg _) c))

theorem dot_lip (b : B.frobeniusNorm ≤ 1) (c : C.frobeniusNorm ≤ 1) :
    |dot A B - dot C D| ≤ (A-C).frobeniusNorm + (B-D).frobeniusNorm := by
  rw [dot,dot,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (pair_lip b c)

theorem op_delta {ε : ℝ} (h : (U-V).opNorm ≤ ε) (a : A.frobeniusNorm ≤ 1) :
    (U*A - V*A).frobeniusNorm ≤ ε := by
  rw [← Matrix.sub_mul]
  exact (frobeniusNorm_mul_le_opNorm_mul _ _).trans
    ((mul_le_of_le_one_right (opNorm_nonneg _) a).trans h)

theorem contract (h : U.opNorm ≤ 1) (A : Matrix I J ℂ) :
    (U*A).frobeniusNorm ≤ A.frobeniusNorm :=
  (frobeniusNorm_mul_le_opNorm_mul _ _).trans
    (mul_le_of_le_one_left (frobeniusNorm_nonneg _) h)

variable [DecidableEq I]

theorem isometry (h : U ∈ unitaryGroup I ℂ) (A : Matrix I J ℂ) :
    (U*A).frobeniusNorm = A.frobeniusNorm :=
  frobeniusNorm_isometry_mul (V := U) h.1 _

theorem pair_cancel (h : U ∈ unitaryGroup I ℂ) (A B : Matrix I J ℂ) :
    pair (U*A) (U*B) = pair A B := by
  rw [pair_adj,← Matrix.mul_assoc,show Uᴴ*U = 1 from h.1,Matrix.one_mul]

theorem dot_cancel (h : U ∈ unitaryGroup I ℂ) (A B : Matrix I J ℂ) :
    dot (U*A) (U*B) = dot A B := by rw [dot,dot,pair_cancel h]

end BabaiDiameter.HS
