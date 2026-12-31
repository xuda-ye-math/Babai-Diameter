import BabaiDiameter.LogLog.BridgeRisk

/-! Covariance and free squared distance for a Gaussian truncated to a
convex region. The finite bridge spends the fraction 2/(n+3) of the
remaining variance at the first step of the induction. The error decays
like 1/n. No limiting stochastic process is needed. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

namespace Region

variable {s : Region d}

theorem Good.split {C a : ℝ} (h : s.Good C) (lo : 0 < a) (hi : a < 1) :
    s.Good ((1-a)*C+2*a^2) := by
  intro r hr x z
  have b : 0 < 1-a := by linarith
  let c : Split := {
    h := √a*r, t := √(1-a)*r, r := r
    hp := mul_pos (sqrt_pos.mpr lo) hr
    tp := mul_pos (sqrt_pos.mpr b) hr
    rp := hr
    balance := by rw [mul_pow,mul_pow,sq_sqrt lo.le,sq_sqrt b.le]; ring }
  have t : c.t^2 = (1-a)*r^2 := by
    change (√(1-a)*r)^2 = _
    rw [mul_pow,sq_sqrt b.le]
  have w : c.w = a := by
    change (√a*r/r)^2 = _
    rw [mul_div_cancel_right₀ _ hr.ne',sq_sqrt lo.le]
  refine (c.improve s h x z).trans_eq ?_
  rw [t,w,show c.r=r from rfl]
  ring

theorem finite_bound (s : Region d) (n : ℕ) : s.Good (8 / ((n:ℝ)+2)) := by
  induction n with
  | zero => exact s.initial.mono (by norm_num)
  | succ n ih =>
    have v : (0:ℝ) ≤ n := Nat.cast_nonneg _
    refine (ih.split (a:=2/((n:ℝ)+3)) (by positivity) ?_).mono ?_
    · exact (div_lt_one (by positivity)).mpr (by linarith)
    rw [Nat.cast_succ,show (n:ℝ)+1+2 = n+3 by ring]
    field_simp
    linarith

theorem risk_le (s : Region d) : s.Good 0 := by
  intro r hr x z
  by_contra! h
  rw [zero_mul,add_zero] at h
  have hp := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt ((8 * (d*r^2)) / (s.risk r z - (d*r^2 + s.score r x z)))
  have h' := (div_lt_iff₀ hp).mp hn
  have low : 8 / ((n:ℝ)+2) * (d*r^2) < s.risk r z - (d*r^2 + s.score r x z) := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith only [hp,h']
  exact (not_le.mpr (by linarith only [low])) (s.finite_bound n r hr x z)

end Region

end BabaiDiameter.LogLog.Bridge
