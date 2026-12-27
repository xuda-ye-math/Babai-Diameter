import BabaiDiameter.HS.Action

/-! Squared triangle inequalities for the errors of approximate invariance. -/
set_option autoImplicit false
namespace BabaiDiameter.HS
open Matrix
variable {I J : Type*} [Fintype I] [Fintype J] (A B C D : Matrix I J ℂ)

theorem le_twice {x y z : ℝ} (xn : 0 ≤ x) (h : x ≤ y+z) : x^2 ≤ 2*y^2 + 2*z^2 :=
  (pow_le_pow_left₀ xn h 2).trans (by linarith only [sq_nonneg (y-z)])

theorem twice :
    (A-C).frobeniusNorm^2 ≤ 2*(A-B).frobeniusNorm^2 + 2*(B-C).frobeniusNorm^2 :=
  le_twice (frobeniusNorm_nonneg _) (frobeniusNorm_sub_le_add_sub _ _ _)

theorem three :
    (A-D).frobeniusNorm^2 ≤ 4*(A-B).frobeniusNorm^2 + 2*(B-C).frobeniusNorm^2 +
      4*(C-D).frobeniusNorm^2 := by
  apply le_trans (b := 2*(B-C).frobeniusNorm^2 +
    2*((A-B).frobeniusNorm+(C-D).frobeniusNorm)^2)
  · apply le_twice (frobeniusNorm_nonneg _)
    linarith only [frobeniusNorm_sub_le_add_sub A B D,frobeniusNorm_sub_le_add_sub B C D]
  · linarith only [sq_nonneg ((A-B).frobeniusNorm-(C-D).frobeniusNorm)]

theorem displacement [DecidableEq I] {U : Matrix I I ℂ} (u : U ∈ unitaryGroup I ℂ) :
    (U*B-B).frobeniusNorm^2 ≤ 2*(U*A-A).frobeniusNorm^2 + 8*(A-B).frobeniusNorm^2 := by
  have le := three (U*B) (U*A) A B
  rw [← Matrix.mul_sub,isometry u,frobeniusNorm_sub_comm B] at le
  linarith only [le]

theorem lower_sq {x : ℝ} (xp : 0 < x) :
    (1-x)*B.frobeniusNorm^2 - (A-B).frobeniusNorm^2/x ≤ A.frobeniusNorm^2 := by
  rw [sub_le_comm,le_div_iff₀ xp]
  have eq := HS.sub_sq B (B-A)
  rw [sub_sub_cancel,frobeniusNorm_sub_comm B A] at eq
  have bd := dot_le B (B-A)
  rw [frobeniusNorm_sub_comm] at bd
  linarith only [congrArg (fun z : ℝ => z*x) eq,mul_le_mul_of_nonneg_right bd xp.le,
    sq_nonneg (x*B.frobeniusNorm-(A-B).frobeniusNorm),
    mul_nonneg xp.le (sq_nonneg (A-B).frobeniusNorm)]

end BabaiDiameter.HS
