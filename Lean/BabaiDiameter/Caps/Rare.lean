import BabaiDiameter.Caps.Expansion

/-! A rare exceptional event contributes little to a tested moment. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
open Design
variable {α I : Type*} [Fintype I] {ν : Law (I → ℂ)} {τ : ℝ} {w : I → ℂ}
  (μ : Law α) (v : α → I → ℂ) {n r k : ℕ} {t E : ℝ}

noncomputable def mask (P : α → Prop) [DecidablePred P] (i : α) : ℂ :=
  if P i then 1 else 0

theorem residual_mask (P : α → Prop) [DecidablePred P] (h : Design ν) (n : ℕ) :
    residual μ v (mask P) ν n = (μ.prod μ).ex fun a =>
      (if P a.1 ∧ P a.2 then (1:ℝ) else 0)*‖ip (v a.1) (v a.2)‖^(2*n) := by
  apply Complex.ofReal_injective
  rw [residual_expand μ v _ h,Law.ex_prod,← cx_real]
  apply cx_congr
  intro i
  rw [← cx_real]
  apply cx_congr
  intro j
  by_cases pi : P i <;> by_cases pj : P j <;> simp [mask,pi,pj]

theorem mask_bound (P : α → Prop) [DecidablePred P] (h : Design ν)
    (cmp : Comparable μ v n t E) : residual μ v (mask P) ν n ≤ μ.pr P*t^(2*n) := by
  have tp := cmp.pos
  have pp := μ.pr_nonneg P
  rw [← sq_le_sq₀ (residual_nn _ _ _ _ _) (by positivity),residual_mask μ v P h]
  have a : ((μ.prod μ).ex fun x => (if P x.1 ∧ P x.2 then (1:ℝ) else 0)^2) = (μ.pr P)^2 := by
    rw [sq (μ.pr P),← Law.pr_prod_and,Law.pr_eq]
    exact Law.ex_congr _ fun _ => by split <;> norm_num
  have b : ((μ.prod μ).ex fun x => (‖ip (v x.1) (v x.2)‖^(2*n))^2) ≤ (t^(2*n))^2 := by
    rw [Law.ex_prod]
    simp only [← pow_mul,show 2*n*2=4*n by omega]
    exact cmp.upper
  apply le_trans ((μ.prod μ).ex_mul_sq_le _ _)
  rw [a,mul_pow]
  exact mul_le_mul_of_nonneg_left b (sq_nonneg _)

theorem rare_bound (P : α → Prop) [DecidablePred P] (h : Design ν)
    (cmp : Comparable μ v n t E) (eq : n=r+k) (hw : l2Norm w = 1)
    (tp : 0 ≤ τ) (ts : τ ≤ 1) (rare : μ.pr P ≤ exp (-(2*n))) :
    fixedValue μ v (mask P) ν r (test w τ (n:=k)) ≤ t^(2*n) := by
  have p := cmp.pos
  subst n
  apply (fixed_bound μ v _ h hw tp r k).trans
  apply le_trans (mul_le_mul_of_nonneg_left (mask_bound μ v P h cmp) (by positivity))
  rw [← mul_assoc]
  apply mul_le_of_le_one_left (by positivity)
  rw [exp_neg] at rare
  have f : (1+2*τ)^k ≤ exp (2*((r+k:ℕ):ℝ)) := by
    have e : 1+2*τ ≤ exp 2 := by linarith only [add_one_le_exp 2,ts]
    apply le_trans (pow_le_pow_left₀ (by positivity) e k)
    rw [← exp_nat_mul,exp_le_exp,Nat.cast_add]
    linarith only [Nat.cast_nonneg (α:=ℝ) r]
  exact (mul_le_mul f rare (μ.pr_nonneg _) (exp_pos _).le).trans_eq (mul_inv_cancel₀ (exp_pos _).ne')

end BabaiDiameter.Moments
