import BabaiDiameter.LogLog.BridgeMargins

/-! The likelihood scale, the change of variance and the available
error budget. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Scale
variable (s : Scale)

theorem ξ_sqrt : s.ξ⁻¹ ≤ √s.R := by
  rw [← s.A_sqrt]
  apply s.ξ_inv.trans
  exact (pow_one _).symm.le.trans (pow_le_pow_right₀ s.A1 (by decide))

theorem scale : 100 * √(s.J*s.R) ≤ s.a*s.T := by
  have cp := s.cp
  have jp := s.Jp
  have xp := s.ξp
  have r := s.power_pos 1151
  have m : 400*s.c * √s.R * s.ξ⁻¹ ≤ s.R^2 := by
    have k := mul_le_mul_of_nonneg_left s.ξ_sqrt (sqrt_nonneg s.R)
    rw [← sq,sq_sqrt s.Rp.le] at k
    rw [mul_assoc,sq]
    exact mul_le_mul (by linarith only [s.R_large,s.c2]) k
      (mul_nonneg (sqrt_nonneg _) (inv_nonneg.mpr xp.le)) s.Rp.le
  have e : s.T = s.power 1151 * s.R^2 := by
    rw [sq,← mul_assoc,s.power_R,s.power_R]
    rfl
  rw [e,a,sqrt_mul jp.le]
  field_simp at m ⊢
  linarith only [m]

theorem budget : 10 * s.a^2 * s.Λ ≤ s.J := by
  have cp := s.cp
  have jp := s.Jp
  have r := s.power_pos 1151
  have a := pow_le_pow_left₀ s.ξp.le s.ξ1 2
  have b := pow_le_pow_left₀ (by norm_num) s.c1 2
  have l : s.Λ ≤ s.power 1151 ^ 2 := by
    rw [Λ,s.power_sq]
    exact s.power_mono (by decide)
  have n : 10*s.ξ^2 * s.Λ ≤ 16*s.c^2 * s.power 1151 ^ 2 :=
    mul_le_mul (by linarith only [a,b]) l s.Λp.le (by positivity)
  rw [Scale.a,div_pow,mul_pow,sq_sqrt jp.le]
  field_simp
  linarith only [n]

def sigma (τ : ℝ) := s.power 1151 / (√s.J * exp τ)

theorem sigma_pos (τ : ℝ) : 0 < s.sigma τ :=
  div_pos (s.power_pos _) (mul_pos (sqrt_pos.mpr s.Jp) (exp_pos _))

theorem sigma_range {τ : ℝ} (h : 0 ≤ τ) (u : τ ≤ log s.R) :
    s.power 1150 ≤ s.sigma τ * √s.J ∧ s.sigma τ * √s.J ≤ s.power 1151 := by
  have e : s.sigma τ * √s.J = s.power 1151 / exp τ := by
    have j := sqrt_pos.mpr s.Jp
    unfold sigma
    field_simp
  rw [e,le_div_iff₀ (exp_pos _),div_le_iff₀ (exp_pos _)]
  constructor
  · have b := exp_le_exp.mpr u
    rw [exp_log s.Rp] at b
    exact (mul_le_mul_of_nonneg_left b (s.power_pos _).le).trans_eq (s.power_R _)
  · exact le_mul_of_one_le_right (s.power_pos _).le (one_le_exp_iff.mpr h)

theorem sigma_balance (τ : ℝ) :
    s.sigma τ * (exp τ * s.a) = s.ξ/(4*s.c) := by
  have u := s.power_pos 1151
  have v := sqrt_pos.mpr s.Jp
  have c := s.cp
  unfold sigma a
  field_simp

end Scale

end BabaiDiameter.LogLog.Bridge
