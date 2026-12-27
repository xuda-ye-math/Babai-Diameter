import BabaiDiameter.Caps.Score

/-! Exponential tests for an adaptively chosen direction. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
open Design
variable {α I : Type*} [Fintype I] {n : ℕ} (μ : Law α) (v : α → I → ℂ)
  (c : α → ℂ) {ν : Law (I → ℂ)} {τ δ : ℝ}

noncomputable def test (w : I → ℂ) (τ : ℝ) (x : Tape I n) :=
  exp (score (fun s => log (weight w τ s)) x / 2)

theorem test_pos (w : I → ℂ) (τ : ℝ) (x : Tape I n) : 0 < test w τ x := exp_pos _

theorem test_square (w : I → ℂ) (tp : 0 ≤ τ) (x : Tape I n) :
    test w τ x^2 = ∏ i, weight w τ (x i) := by
  rw [test,sq,← exp_add,add_halves,score,exp_sum]
  exact prod_congr rfl fun i _ => exp_log (weight_pos w tp (x i))

theorem weighted_exp (ρ : Law α) {q f : α → ℝ} (nn : ∀ x, 0 ≤ q x)
    {b : ℝ} (lower : b * ρ.ex q ≤ ρ.ex (fun x => q x*f x)) :
    exp (b/2)*ρ.ex q ≤ ρ.ex (fun x => q x*exp (f x/2)) := by
  have le (x : α) : exp (b/2) * (q x * f x/2 - q x*(b/2) + q x) ≤ q x * exp (f x/2) := by
    have t := mul_le_mul_of_nonneg_left (add_one_le_exp (f x/2-b/2))
      (mul_nonneg (nn x) (exp_pos (b/2)).le)
    rw [mul_assoc (q x) (exp (b/2)) (exp _),← exp_add,add_sub_cancel] at t
    exact le_trans (le_of_eq (by ring)) t
  apply le_trans _ (ρ.ex_mono le)
  rw [Law.ex_const_mul,Law.ex_add,Law.ex_sub,Law.ex_div_const,Law.ex_mul_const]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  linarith only [lower]

noncomputable def gain (τ δ : ℝ) (n : ℕ) := exp (n * (τ*(2-δ-6*τ))/2)

theorem adaptive (h : Design ν) (tp : 0 ≤ τ) (hot : Hot μ v c ν n δ) :
    ∃ w, l2Norm w = 1 ∧ gain τ δ (n+1)*residual μ v c ν (n+1) ≤
      (tapeLaw ν (n+1)).ex (fun x => ‖polynomial μ v c x‖^2 * test w τ x) := by
  unfold Hot burst at hot
  rw [residual_as_flux] at hot
  have fe (s : Draw I) :
      residual μ v (update v c s) ν n = flux μ v (tapeLaw ν n) (extend v c) s :=
    congrFun (residual_flux _ _ _ _ _) s
  simp only [fe] at hot
  obtain ⟨w,hw,obs⟩ := h.flux_observe μ v (tapeLaw ν n) (extend v c) tp hot
  refine ⟨w,hw,?_⟩
  apply weighted_exp _ (q:=fun x => ‖polynomial μ v c x‖^2)
    (f:=score (fun s => log (weight w τ s))) (fun _ => sq_nonneg _)
  rw [slot_share,Nat.cast_succ,mul_assoc]
  change _ * (_ * residual μ v c ν (n+1)) ≤ _
  rw [residual_as_flux]
  simp only [fe]
  exact mul_le_mul_of_nonneg_left obs (by positivity)

end BabaiDiameter.Moments
