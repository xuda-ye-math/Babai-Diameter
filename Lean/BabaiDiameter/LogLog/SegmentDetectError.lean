import BabaiDiameter.LogLog.SegmentRich

/-! The density allowance pays for the local multiplication errors and
for transferring the final state to the exact representation. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge.Segment
open Matrix Real Screen
open scoped Classical ComplexOrder MatrixOrder

namespace Detect

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P} {t h : ℝ}

theorem density (a : Segment x) (r : Rates s) :
    x.base*((1/ν x)*r.d.factorBound) ≤ (s.R:ℝ)^201 := by
  have fr := (le_mul_of_one_le_left (r.Cp.le.trans r.d.le_factor)
    (by norm_num : (1:ℝ) ≤ 10^20)).trans r.fa
  have jr : s.J ≤ (s.R:ℝ) :=
    (log_le_sub_one_of_pos s.Rp).trans (sub_le_self _ zero_le_one)
  have le := fr.trans (r.Aq.trans (s.q_le.trans (s.ℓ_le_J.trans jr)))
  rw [← mul_assoc,ν,one_div,inv_div,mul_div_cancel₀ _ a.bp.ne',pow_succ (s.R:ℝ) 200]
  exact mul_le_mul_of_nonneg_left le (pow_nonneg s.Rp.le _)

theorem weighted (a : Segment x) (w : World s) {b : ℝ}
    (cost : x.base*b ≤ (s.R:ℝ)^201) :
    3*(10*√x.base/(s.R:ℝ)^250)*√b ≤ 1/(s.R:ℝ)^148 := by
  have cap : 30 ≤ (s.R:ℝ) := by linarith only [Rich.high w,add_one_le_exp 600]
  have root : √x.base*√b ≤ (s.R:ℝ)^101 := by
    rw [← sqrt_mul a.bp.le,sqrt_le_left (pow_nonneg s.Rp.le _),← pow_mul]
    exact cost.trans (pow_le_pow_right₀ s.R1 (by decide))
  have rr := s.Rp
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  calc
    _ = 30*(√x.base*√b)*(s.R:ℝ)^148 := by ring
    _ ≤ (s.R:ℝ)*(s.R:ℝ)^101*(s.R:ℝ)^148 := by gcongr
    _ = _ := by ring

theorem tolerance (high : 100*h ≤ s.J) :
    1/(s.R:ℝ)^148 ≤ exp (-(50*h)) := by
  rw [exp_neg,← one_div]
  apply one_div_le_one_div_of_le (exp_pos _)
  rw [← le_log_iff_exp_le (pow_pos s.Rp _),log_pow,Nat.cast_ofNat]
  change 50*h ≤ 148*s.J
  linarith only [high,s.Jp]

theorem small (high : 100*h ≤ s.J) :
    1/(s.R:ℝ)^148 ≤ exp (-h) := by
  rw [exp_neg,← one_div]
  apply one_div_le_one_div_of_le (exp_pos _)
  rw [← le_log_iff_exp_le (pow_pos s.Rp _),log_pow,Nat.cast_ofNat]
  change h ≤ 148*s.J
  linarith only [high,s.Jp]

set_option maxRecDepth 4096 in
theorem model (a : Segment x) (w : World s) (r : Rates s) (high : 100*h ≤ s.J) :
    Model (x.balls.sets s.R) (exp (-(50*h))) ((1/ν x)*r.d.factorBound) a.M := by
  have p : 0 ≤ (1/ν x)*r.d.factorBound :=
    mul_nonneg (one_div_pos.mpr a.vp).le (r.Cp.le.trans r.d.le_factor)
  have e := Bridge.model a.U a.W a.iso a.M a.uni a.localModel a.near p
  exact ⟨e.laws,fun hx hy hxy v b =>
    (e.act_error hx hy hxy v b).trans ((weighted a w (density a r)).trans (tolerance high))⟩

theorem error (a : Segment x) (w : World s) {ρ : Matrix a.I a.I ℂ}
    (st : Quantum.State ρ) (cost : x.base*ρ.opNorm ≤ (s.R:ℝ)^201) :
    ∀ z ∈ x.balls.sets s.R,
      ((a.U z*a.W-a.W*a.M z)*CFC.sqrt ρ).frobeniusNorm ≤ 1/(s.R:ℝ)^148 := by
  intro z hz
  refine (Bridge.root_frob ρ st _ (a.near z hz)).trans ?_
  apply le_trans _ (weighted a w cost)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (by norm_num))
    (sqrt_nonneg _)

end Detect
end BabaiDiameter.LogLog.Bridge.Segment
