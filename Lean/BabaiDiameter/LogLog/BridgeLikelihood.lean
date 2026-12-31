import BabaiDiameter.LogLog.BridgeCounting

/-! Lower Gaussian mass of the orbit comparison region. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {G : Type} [Group G] {d : ℕ}

namespace Orbit

variable (s : Orbit G d)

theorem small_tail : exp (-s.J*s.R/2) ≤ exp (-2*s.J)/16 := by
  have e : exp ((4:ℝ)*log 2) = 16 := by
    rw [show (4:ℝ) = ↑(4:ℕ) by norm_num,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]
    norm_num
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 16),← e,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left s.R_lower s.Jp.le,s.J_lower,s.Jp]

theorem likelihood_factor :
    7/5 * exp (-2*s.J) ≤ exp (-s.J-2*s.a^2*s.Λ) := by
  have l := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at l
  have m : 7/5 ≤ exp (s.J-2*s.a^2*s.Λ) := by
    apply le_trans _ (add_one_le_exp _)
    linarith only [l,s.J_lower,s.budget]
  apply (mul_le_mul_of_nonneg_right m (exp_nonneg _)).trans_eq
  rw [← exp_add]
  congr 1
  ring

theorem probability_bound :
    exp (-2*s.J) ≤ exp (-s.J-2*s.a^2*s.Λ)*(1-exp (-s.J*s.R/2))-exp (-s.J*s.R/2) := by
  have e : exp (-2*s.J) ≤ 1 := exp_le_one_iff.mpr (by linarith only [s.Jp])
  have b : 15/16 ≤ 1-exp (-s.J*s.R/2) := by linarith only [e,s.small_tail]
  have m := mul_le_mul s.likelihood_factor b (by norm_num) (exp_nonneg _)
  linarith only [m,s.small_tail,exp_pos (-2*s.J)]

end Orbit

theorem likelihood [Fintype G] (s : Orbit G d) (into : s.Cover) :
    exp (-2*s.J) ≤ (stdGaussian (E d)).real
      {z | ∀ g ∈ s.A s.L, ⟪z,s.b g⟫ ≤ s.a*(‖s.b g‖^2+s.Λ)} :=
  s.probability_bound.trans (s.mass_L into)

end BabaiDiameter.LogLog.Bridge
