import BabaiDiameter.Correction.Increment

/-! Polar correction retains the quadratic improvement of the multiplicative defect. -/
set_option autoImplicit false
namespace BabaiDiameter.Correction
open Matrix HS
open scoped Matrix.Norms.L2Operator
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I] {δ : ℝ}

variable [Finite G] {f : G → Matrix I I ℂ} (p : Almost f δ)

noncomputable def improve (f : G → Matrix I I ℂ) (x : G) := polarUnitary (smooth f x)

include p

theorem Almost.polar (x : G) : (improve f x - smooth f x).opNorm ≤ 2*δ^2 := by
  apply (polar_error _).trans
  have h (y : G) : ((increment f x y)ᴴ - (f x)ᴴ).opNorm ≤ δ := by
    rw [← conjTranspose_sub,opNorm_conjTranspose]
    exact p.close _ _
  have a (y : G) : (increment f x y)ᴴ * increment f x y = 1 := (p.unit _ _).1
  have k := covariance (unif G) h (p.close x)
  simp only [a,avg_const,← avg_adj] at k
  exact k

theorem Almost.improved : Almost (improve f) (8*δ^2) where
  unitary _ := polar_unitary _
  error x y := by
    have b := (opNorm_mul_sub_mul_le (p.smooth_contraction x)
      (opNorm_le_one_of_unitary (polar_unitary (smooth f y)))).trans
      (add_le_add (p.polar x) (p.polar y))
    rw [opNorm_sub_comm] at b
    have c := (opNorm_sub_le_add_sub _ _ _).trans (add_le_add (p.smooth_error x y) b)
    exact ((opNorm_sub_le_add_sub _ _ _).trans (add_le_add (p.polar _) c)).trans_eq (by ring)

theorem Almost.step (lt : δ ≤ 1/16) :
    Almost (improve f) (δ/2) ∧ ∀ x, (improve f x - f x).opNorm ≤ 2*δ := by
  have nn := (opNorm_nonneg _).trans (p.error 1 1)
  have bd : 8*δ^2 ≤ δ/2 := by nlinarith
  refine ⟨⟨p.improved.unitary,fun x y => (p.improved.error x y).trans bd⟩,?_⟩
  intro x
  apply ((opNorm_sub_le_add_sub _ _ _).trans (add_le_add (p.polar x) (p.smooth_close x))).trans
  nlinarith

end BabaiDiameter.Correction
