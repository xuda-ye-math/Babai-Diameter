import BabaiDiameter.Caps.Outside

/-! Combine the estimates inside and outside a thin cap. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
variable {α I : Type*} [Fintype I] {ν : Law (I → ℂ)} {τ η t E : ℝ} {w : I → ℂ}
  {μ : Law α} {v : α → I → ℂ} {n r k : ℕ}

theorem split_poly (P : α → Prop) [DecidablePred P] (μ : Law α) (v : α → I → ℂ)
    (x : Tape I r) (y : Tape I k) :
    ‖polynomial μ v (extend v (fun _ => 1) x) y‖^2 ≤
      2*‖polynomial μ v (extend v (mask P) x) y‖^2 +
      2*‖polynomial μ v (extend v (mask fun a => ¬ P a) x) y‖^2 := by
  have eq : polynomial μ v (extend v (fun _ => 1) x) y =
      polynomial μ v (extend v (mask P) x) y +
      polynomial μ v (extend v (mask fun a => ¬ P a) x) y := by
    unfold polynomial
    rw [← cx_add]
    refine cx_congr _ fun i => ?_
    by_cases a : P i <;> simp [extend,mask,a]
  rw [eq]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  exact (show ∀ a b : ℝ, (a+b)^2 ≤ 2*a^2+2*b^2 from
    fun a b => by linarith only [sq_nonneg (a-b)]) _ _

theorem split_fixed (P : α → Prop) [DecidablePred P] (μ : Law α) (v : α → I → ℂ)
    (ν : Law (I → ℂ)) (r : ℕ) (T : Tape I k → ℝ) :
    fixedValue μ v (fun _ => 1) ν r T ≤
      2*fixedValue μ v (mask P) ν r T + 2*fixedValue μ v (mask fun a => ¬ P a) ν r T := by
  unfold fixedValue
  rw [← Law.ex_const_mul,← Law.ex_const_mul,← Law.ex_add]
  apply Law.ex_mono
  intro x
  rw [← mul_assoc,← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold residual
  rw [← Law.ex_const_mul,← Law.ex_const_mul,← Law.ex_add]
  exact Law.ex_mono _ (split_poly P μ v x)

theorem fixed_upper (h : Design ν) (cmp : Comparable μ v n t E) (eq : n=r+k)
    (hw : l2Norm w = 1) (hs : η ≤ 1) (tp : 0 ≤ τ) (ts : τ ≤ 1)
    (rare : μ.pr (fun a => (1-η)*t < ‖ip (v a) w‖^2) ≤ exp (-(2*n))) :
    fixedValue μ v (fun _ => 1) ν r (test w τ (n:=k)) ≤
      6*exp (k*((2-η)*τ))*t^(2*n) := by
  let P := fun a => (1-η)*t < ‖ip (v a) w‖^2
  have lo := rare_bound μ v P h cmp eq hw tp ts rare
  have hi := off_cap (fun a => ¬ P a) (fun _ ha => le_of_not_gt ha) h hw tp hs cmp eq
  have base : 1 ≤ 1+(2-η)*τ := by nlinarith
  have le : (1+(2-η)*τ)^k ≤ exp (k*((2-η)*τ)) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (zero_le_one.trans base) (by linarith [add_one_le_exp ((2-η)*τ)]) _
  have nn := pow_nonneg cmp.pos.le (2*n)
  apply (split_fixed P μ v ν r _).trans
  linarith only [lo,hi,mul_le_mul_of_nonneg_right le nn,
    mul_le_mul_of_nonneg_right (one_le_pow₀ base (n:=k)) nn]

end BabaiDiameter.Moments
