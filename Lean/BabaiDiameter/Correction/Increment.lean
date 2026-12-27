import BabaiDiameter.Correction.Average

/-! Smoothing a unitary map using multiplicative increments. -/
set_option autoImplicit false
namespace BabaiDiameter.Correction
open Matrix HS
open scoped Matrix.Norms.L2Operator
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I] {δ : ℝ}

structure Almost (f : G → Matrix I I ℂ) (δ : ℝ) : Prop where
  unitary : ∀ x, f x ∈ unitaryGroup I ℂ
  error : ∀ x y, (f (x*y) - f x*f y).opNorm ≤ δ

variable {f : G → Matrix I I ℂ} (p : Almost f δ)

noncomputable def increment (f : G → Matrix I I ℂ) (x y : G) := f (x*y)*(f y)ᴴ

include p

theorem Almost.unit (x y : G) : increment f x y ∈ unitaryGroup I ℂ :=
  mul_mem (p.unitary _) (Unitary.star_mem (p.unitary _))

theorem Almost.left (x : G) : (f x)ᴴ*f x = 1 := (p.unitary x).1

theorem Almost.close (x y : G) : (increment f x y - f x).opNorm ≤ δ := by
  rw [← opNorm_mul_unitary _ (p.unitary y),increment,Matrix.sub_mul,Matrix.mul_assoc,
    p.left,Matrix.mul_one]
  exact p.error _ _

theorem Almost.cocycle (x y z : G) :
    increment f x (y*z)*increment f y z = increment f (x*y) z := by
  rw [increment,increment,increment,← Matrix.mul_assoc,Matrix.mul_assoc (f (x*(y*z))),
    p.left,Matrix.mul_one,mul_assoc]

variable [Finite G]
noncomputable def smooth (f : G → Matrix I I ℂ) (x : G) := avg (unif G) (increment f x)

theorem Almost.smooth_close (x : G) : (smooth f x - f x).opNorm ≤ δ :=
  close_avg _ (p.close _)

theorem Almost.smooth_contraction (x : G) : (smooth f x).opNorm ≤ 1 :=
  op_avg _ fun y => opNorm_le_one_of_unitary (p.unit _ y)

theorem Almost.smooth_error (x y : G) :
    (smooth f (x*y) - smooth f x * smooth f y).opNorm ≤ 2*δ^2 := by
  have h : avg (unif G) (fun z => increment f x (y*z)) = smooth f x := by
    apply HS.dot_ext
    intro A
    rw [avg_dot,smooth,avg_dot]
    exact ex_unif_equiv (Equiv.mulLeft y) (fun z => HS.dot (increment f x z) A)
  have t := covariance (unif G) (f := fun z => increment f x (y*z))
    (fun _ => p.close _ _) (p.close y)
  simp only [p.cocycle,h] at t
  exact t

end BabaiDiameter.Correction
