import BabaiDiameter.HS.Action

/-! Conjugation on the Hilbert-Schmidt space. -/
set_option autoImplicit false
namespace BabaiDiameter.Balance
open Matrix HS Finset
variable {I J : Type*} [Fintype I] [Fintype J] {H K : Matrix I I ℂ}

noncomputable def rot (H A : Matrix I I ℂ) := H * A * Hᴴ

theorem rot_mul (H K A : Matrix I I ℂ) :
    rot (H*K) A = rot H (rot K A) := by
  simp only [rot,conjTranspose_mul,Matrix.mul_assoc]

theorem rot_sum (H : Matrix I I ℂ) (A : J → Matrix I I ℂ) :
    rot H (∑ j, A j) = ∑ j, rot H (A j) := by
  simp only [rot,Matrix.mul_sum,Matrix.sum_mul]

theorem sum_dot (A : J → Matrix I I ℂ) (B : Matrix I I ℂ) :
    dot (∑ j, A j) B = ∑ j, dot (A j) B := by
  simp only [dot,pair,conjTranspose_sum,Matrix.sum_mul,trace_sum,Complex.re_sum]

theorem dot_sum (B : Matrix I I ℂ) (A : J → Matrix I I ℂ) :
    dot B (∑ j, A j) = ∑ j, dot B (A j) := by
  simp only [dot,pair,Matrix.mul_sum,trace_sum,Complex.re_sum]

variable [DecidableEq I]
theorem adj (h : H ∈ unitaryGroup I ℂ) : Hᴴ ∈ unitaryGroup I ℂ :=
  Unitary.star_mem h

theorem right (h : H ∈ unitaryGroup I ℂ) (A : Matrix J I ℂ) :
    (A*H).frobeniusNorm = A.frobeniusNorm :=
  frobeniusNorm_mul_coisometry _ h.2

theorem rotated (h : H ∈ unitaryGroup I ℂ) (A : Matrix I I ℂ) :
    (rot H A).frobeniusNorm = A.frobeniusNorm := by
  rw [rot,right (adj h),isometry h]

theorem comm (h : H ∈ unitaryGroup I ℂ) (A : Matrix I I ℂ) :
    (H*A-A*H).frobeniusNorm = (rot H A-A).frobeniusNorm := by
  rw [← right (adj h) (H*A-A*H),Matrix.sub_mul,Matrix.mul_assoc A,
    show H*Hᴴ = 1 from h.2,Matrix.mul_one,rot]

theorem energy (h : H ∈ unitaryGroup I ℂ) (A : J → Matrix I I ℂ) :
    ∑ j, 2 * dot (∑ i, A i) (rot H (A j)-A j) =
      - (H*(∑ i, A i)-(∑ i, A i)*H).frobeniusNorm^2 := by
  rw [← Finset.mul_sum,← dot_sum,sum_sub_distrib,← rot_sum,dot_sub,dot_self,
    comm h,HS.sub_sq,rotated h,dot_swap]
  ring

end BabaiDiameter.Balance
