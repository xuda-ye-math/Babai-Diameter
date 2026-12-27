import BabaiDiameter.Caps.Constraint

/-! The cost of testing a rare part of the input distribution. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
open Design
variable {α I : Type*} [Fintype I] {ν : Law (I → ℂ)}
  (μ : Law α) (v : α → I → ℂ) (c : α → ℂ)
  {r k : ℕ} {τ : ℝ} {w : I → ℂ}

noncomputable def tests (w : I → ℂ) (τ : ℝ) (x : Tape I k) :=
  ∏ i, weight w τ (x i)

theorem tests_nn (tp : 0 ≤ τ) (w : I → ℂ) (x : Tape I k) : 0 ≤ tests w τ x :=
  prod_nonneg fun _ _ => (weight_pos _ tp _).le

theorem tests_last (w : I → ℂ) (τ : ℝ) (x : Tape I k) (s : Draw I) :
    tests w τ (Radial.append x s) = tests w τ x * weight w τ s := by
  simp only [tests,Fin.prod_univ_castSucc,Radial.append,Fin.snoc_castSucc,Fin.snoc_last]

noncomputable def weighted (ν : Law (I → ℂ)) (w : I → ℂ) (τ : ℝ) (k : ℕ) :=
  (tapeLaw ν k).ex fun x => ‖polynomial μ v c x‖^2 * tests w τ x

theorem weighted_step (ν : Law (I → ℂ)) (w : I → ℂ) (τ : ℝ) (k : ℕ) :
    weighted μ v c ν w τ (k+1) = (ν.prod ν).ex
      (fun s => weighted μ v (update v c s) ν w τ k * weight w τ s) := by
  unfold weighted tapeLaw
  rw [Radial.ex_snoc,Law.ex_comm]
  simp only [polynomial_snoc,tests_last,← mul_assoc,Law.ex_mul_const]

theorem weighted_bound (h : Design ν) (hw : l2Norm w = 1) (tp : 0 ≤ τ) (k : ℕ) :
    weighted μ v c ν w τ k ≤ (1+2*τ)^k * residual μ v c ν k := by
  induction k generalizing c with
  | zero => simp [weighted,residual,tests]
  | succ k ih =>
    rw [weighted_step,pow_succ,mul_assoc]
    have up := h.flux_weight_upper μ v (tapeLaw ν k) (extend v c) hw tp
    rw [← residual_as_flux] at up
    apply le_trans _ (mul_le_mul_of_nonneg_left up (by positivity))
    rw [← Law.ex_const_mul]
    apply Law.ex_mono
    intro s
    rw [← mul_assoc,← congrFun (residual_flux μ v c ν k) s]
    exact mul_le_mul_of_nonneg_right (ih _) (weight_pos _ tp _).le

theorem fixed_as_weighted (ν : Law (I → ℂ)) (r k : ℕ) (w : I → ℂ) (tp : 0 ≤ τ) :
    fixedValue μ v c ν r (test w τ (n:=k)) =
      (tapeLaw ν r).ex (fun x => weighted μ v (extend v c x) ν w τ k) := by
  unfold fixedValue weighted residual
  rw [Law.ex_comm (tapeLaw ν r)]
  apply Law.ex_congr
  intro y
  rw [test_square _ tp]
  simp only [Law.ex_mul_const,tests]
  rw [show (fun x : Tape I r => ‖polynomial μ v (extend v c x) y‖^2) =
      (fun x => ‖polynomial μ v (extend v c y) x‖^2) by
        funext x; rw [polynomial_swap]]

theorem fixed_bound (h : Design ν) (hw : l2Norm w = 1) (tp : 0 ≤ τ) (r k : ℕ) :
    fixedValue μ v c ν r (test w τ (n:=k)) ≤ (1+2*τ)^k * residual μ v c ν (r+k) := by
  rw [fixed_as_weighted _ _ _ _ _ _ _ tp,residual_add,← Law.ex_const_mul]
  exact Law.ex_mono _ fun _ => weighted_bound _ _ _ h hw tp k

end BabaiDiameter.Moments
