import BabaiDiameter.Foundations.LocalModel
import BabaiDiameter.Moments.Mixed

/-! Rectangular matrix vectors and the complex Hilbert-Schmidt pairing. -/
set_option autoImplicit false
namespace BabaiDiameter.HS
open Matrix Finset Moments
open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] (A B C : Matrix I J ℂ)

def vec (A : Matrix I J ℂ) (p : I × J) := A p.1 p.2

noncomputable def pair (A B : Matrix I J ℂ) := (Aᴴ*B).trace

noncomputable def dot (A B : Matrix I J ℂ) := (pair A B).re

theorem vec_norm : l2Norm (vec A) = A.frobeniusNorm :=
  (frobeniusNorm_eq_l2Norm A).symm

theorem vec_ip : ip (vec A) (vec B) = pair A B := by
  rw [ip,dotProduct,Fintype.sum_prod_type_right]
  rfl

theorem pair_self : pair A A = (A.frobeniusNorm^2:ℝ) :=
  trace_conjTranspose_mul_self_eq_frobeniusNorm_sq A

theorem pair_swap : pair A B = conj (pair B A) := by
  rw [← vec_ip,← vec_ip,ip_swap]

theorem pair_le : ‖pair A B‖ ≤ A.frobeniusNorm*B.frobeniusNorm := by
  rw [← vec_ip,← vec_norm,← vec_norm]
  exact ip_norm _ _

theorem dot_le : dot A B ≤ A.frobeniusNorm*B.frobeniusNorm :=
  (Complex.re_le_norm _).trans (pair_le _ _)

theorem dot_self : dot A A = A.frobeniusNorm^2 := by rw [dot,pair_self,Complex.ofReal_re]

theorem dot_swap : dot A B = dot B A := by rw [dot,dot,pair_swap,Complex.conj_re]

theorem sub_sq :
    (A-B).frobeniusNorm^2 = A.frobeniusNorm^2 - 2*dot A B + B.frobeniusNorm^2 :=
  frobeniusNorm_sub_sq _ _

theorem add_sq :
    (A+B).frobeniusNorm^2 = A.frobeniusNorm^2 + 2*dot A B + B.frobeniusNorm^2 :=
  frobeniusNorm_add_sq _ _

theorem pair_sub : pair A (B-C) = pair A B - pair A C := by
  simp only [pair,Matrix.mul_sub,trace_sub]

theorem sub_pair : pair (A-B) C = pair A C - pair B C := by
  simp only [pair,conjTranspose_sub,Matrix.sub_mul,trace_sub]

theorem dot_sub : dot A (B-C) = dot A B - dot A C := by
  rw [dot,pair_sub,Complex.sub_re]; rfl

theorem sub_dot : dot (A-B) C = dot A C - dot B C := by
  rw [dot,sub_pair,Complex.sub_re]; rfl

theorem dot_ext (h : ∀ X, dot A X = dot B X) : A = B := by
  have e : (A-B).frobeniusNorm^2 = 0 := by rw [← dot_self,sub_dot,h,sub_self]
  exact sub_eq_zero.mp (frobeniusNorm_eq_zero.mp (sq_eq_zero_iff.mp e))

end BabaiDiameter.HS
