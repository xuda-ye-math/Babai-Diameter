import Shared.Probability.Uniform
import BabaiDiameter.Basic

/-! A logarithmic bound on a distribution with uniformly small atoms. -/
set_option autoImplicit false
namespace BabaiDiameter.Density
open Real Finset
variable {A : Type*} [Fintype A] {b : ℝ}

theorem entropy (μ : Law A) (w : A → ℝ) (pos : ∀ a, 0 < w a)
    (flat : ∀ a, μ.mass a ≤ exp (-b)) :
    b + μ.ex (fun a => log (w a)) ≤ log (∑ a, w a) := by
  let Z := ∑ a, w a
  have nz := μ.support_nonempty
  let : Nonempty A := ⟨nz.choose⟩
  have zp : 0 < Z := sum_pos (fun a _ => pos a) univ_nonempty
  have hi : μ.ex (fun a => exp b * w a / Z) ≤ 1 := by
    rw [μ.ex_div_const,μ.ex_const_mul,μ.ex_eq_sum_mass]
    have le := sum_le_sum (s:=univ) (fun a _ => mul_le_mul_of_nonneg_right (flat a) (pos a).le)
    rw [← Finset.mul_sum] at le
    apply (div_le_iff₀ zp).mpr
    apply (mul_le_mul_of_nonneg_left le (exp_pos b).le).trans_eq
    rw [← mul_assoc,← exp_add,add_neg_cancel,exp_zero]
  have step (a : A) : b + log (w a) - log Z ≤ exp b * w a / Z - 1 := by
    have wp := pos a
    have le := log_le_sub_one_of_pos (by positivity : 0 < exp b * w a / Z)
    rwa [log_div (by positivity) zp.ne',log_mul (exp_pos _).ne' wp.ne',log_exp] at le
  have le := μ.ex_mono step
  rw [μ.ex_sub,μ.ex_add,μ.ex_sub,μ.ex_const,μ.ex_const,μ.ex_const] at le
  exact show b + μ.ex (fun a => log (w a)) ≤ log Z by linarith only [hi,le]

end BabaiDiameter.Density
