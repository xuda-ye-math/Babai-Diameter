import BabaiDiameter.LogLog.GaussRotate
import BabaiDiameter.LogLog.GaussBaseApply

/-! Likelihood and posterior weights for a finite mixture of centered Gaussian laws. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Gauss

open Real Matrix ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

variable {Λ : Type} [Fintype Λ] (μ : Law Λ) (A : Λ → Matrix I I ℂ)

def like (z : E I) : ℝ := μ.ex (fun i => Real.exp (ll (A i) z))

def obs (f : E I → ℝ) : ℝ := μ.ex (fun i => ∫ z, f z ∂law (A i))

omit [Fintype Λ] in
theorem like_pos (z : E I) : 0 < like μ A z := μ.ex_pos (fun _ => exp_pos _)

def posterior (z : E I) : Law Λ :=
  Law.ofMass (fun i => μ.mass i * Real.exp (ll (A i) z) / like μ A z)
    (fun i => div_nonneg (mul_nonneg (μ.mass_nonneg i) (exp_pos _).le) (like_pos μ A z).le)
    (by
      rw [←Finset.sum_div,←μ.ex_eq_sum_mass]
      exact div_self (like_pos μ A z).ne')

theorem post_mass (z : E I) (i : Λ) :
    (posterior μ A z).mass i = μ.mass i * Real.exp (ll (A i) z) / like μ A z := by
  rw [posterior,Law.mass_ofMass]

theorem continuous_like : Continuous (like μ A) := by
  unfold like
  simp_rw [μ.ex_eq_sum_mass]
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_ll _).rexp)

theorem continuous_post_mass (i : Λ) : Continuous (fun z => (posterior μ A z).mass i) := by
  simp only [post_mass]
  exact (continuous_const.mul (continuous_ll _).rexp).div (continuous_like μ A)
    (fun z => (like_pos μ A z).ne')

theorem continuous_log_like : Continuous (fun z => log (like μ A z)) :=
  (continuous_like μ A).log (fun z => (like_pos μ A z).ne')

end BabaiDiameter.LogLog.Gauss
