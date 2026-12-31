import BabaiDiameter.LogLog.BridgeFrame

/-! Errors incurred by the center and the tolerance fit in the
quadratic budget at every eligible standard deviation. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Scale
variable (s : Scale) {σ ε t : ℝ}

def Window (σ ε t : ℝ) :=
  s.power 1150 ≤ σ*√s.J ∧ σ*√s.J ≤ s.power 1151 ∧
  exp (-log s.R/100) ≤ ε ∧ ε ≤ 1 ∧ t ∈ Icc (σ^2/2) (σ^2)

theorem low_square (h : s.power 1150 ≤ σ*√s.J) :
    s.power 2300 ≤ σ^2*s.J := by
  have a := pow_le_pow_left₀ (s.power_pos _).le h 2
  rw [s.power_sq,mul_pow,sq_sqrt s.Jp.le] at a
  exact a

theorem variance_budget (h : s.power 1150 ≤ σ*√s.J) :
    s.Λ ≤ σ^2*(s.J/log s.R) := by
  rw [← mul_div_assoc,le_div_iff₀ s.log_pos]
  apply le_trans _ (s.low_square h)
  apply (mul_le_mul_of_nonneg_left (log_le_self s.Rp.le) s.Λp.le).trans
  rw [Λ,s.power_R]
  exact s.power_mono (by decide)

theorem center_budget (h : s.power 1150 ≤ σ*√s.J) (low : exp (-log s.R/100) ≤ ε) :
    s.ρ^2 ≤ ε*σ^2*(s.J/log s.R) := by
  have e := (exp_pos _).trans_le low
  have r := (s.ε_inv low).trans s.A_le
  rw [mul_assoc,← inv_mul_le_iff₀ e]
  apply le_trans _ (s.variance_budget h)
  apply (mul_le_mul_of_nonneg_right r (sq_nonneg _)).trans
  rw [mul_comm,ρ,s.power_sq,s.power_R,Λ]
  exact s.power_mono (by decide)

namespace Window
variable {s : Scale} (w : s.Window σ ε t)
include w

theorem sp : 0 < σ :=
  pos_of_mul_pos_left ((s.power_pos _).trans_le w.1) (sqrt_nonneg s.J)

theorem ep : 0 < ε := (exp_pos _).trans_le w.2.2.1

theorem tp : 0 < t := (half_pos (sq_pos_of_pos w.sp)).trans_le w.2.2.2.2.1

theorem e1 : ε ≤ 1 := w.2.2.2.1

theorem inv : ε⁻¹ ≤ s.A := s.ε_inv w.2.2.1

theorem st : t ≤ σ^2 := w.2.2.2.2.2

theorem high_square : σ^2*s.J ≤ s.power 2302 := by
  have b := pow_le_pow_left₀ (mul_nonneg w.sp.le (sqrt_nonneg _)) w.2.1 2
  rw [mul_pow,sq_sqrt s.Jp.le,s.power_sq] at b
  exact b

theorem time_noise {u : ℝ} (hu : u ≤ s.J*s.R) : √(t*u) ≤ s.T := by
  have a := (mul_le_mul_of_nonneg_left hu w.tp.le).trans
    (mul_le_mul_of_nonneg_right w.st (mul_nonneg s.Jp.le s.Rp.le))
  apply (sqrt_le_iff.mpr ⟨s.Tp.le,a.trans ?_⟩)
  rw [← mul_assoc,T,s.power_sq]
  apply (mul_le_mul_of_nonneg_right w.high_square s.Rp.le).trans
  rw [s.power_R]
  exact s.power_mono (by decide)

end Window
end Scale

end BabaiDiameter.LogLog.Bridge
