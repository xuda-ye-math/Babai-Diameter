import BabaiDiameter.LogLog.LowLift

/-! A bound on the largest non-alternating factor closes the window estimate.
The same lift then works inside the initial window. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

namespace Low
variable {x : Stage s} {t : ℝ}

variable {w : World s} {r : Rates s} {M : ℝ}

def budget (s : Scales) (t : ℝ) := 10^7+s.q*s.ℓ+t/s.ℓ

theorem budget_pos (u : Span s t) : 1 ≤ budget s t := by
  unfold budget
  linarith only [mul_nonneg s.qp.le s.ℓp.le,div_nonneg u.pos.le s.ℓp.le]

theorem priced (u : Span s t) : s.q*budget s t ≤ 2*s.J+t := by
  have z : s.q*(t/s.ℓ) ≤ t := by
    rw [← mul_div_assoc,div_le_iff₀ s.ℓp,mul_comm]
    exact mul_le_mul_of_nonneg_left s.q_le u.pos.le
  have v := mul_le_mul_of_nonneg_right
    (by linarith only [s.ℓ_large] : 10^7 ≤ s.ℓ) s.qp.le
  have m := mul_le_mul_of_nonneg_right (le_self_pow₀ s.q1 (by decide : 2 ≠ 0)) s.ℓp.le
  unfold budget
  linarith only [z,v,m,s.Jlo]

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 600 in
theorem Funds.charge (p : Funds w r) (u : Span s t) (pos : 0 ≤ M)
    (le : M ≤ 10^8*w.e.C*(budget s t)^2) :
    10^480*toll M ≤ s.q*budget s t := by
  have dp : 0 ≤ budget s t := zero_le_one.trans (budget_pos u)
  have ap := r.pos
  have v : 1 ≤ 10^8*r.A := by linarith only [r.one]
  have z : M ≤ (10^8*r.A*budget s t)^2 := by
    rw [mul_pow]
    exact le.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left p.degree
      (by positivity : (0:ℝ) ≤ 10^8)).trans (le_self_pow₀ v (by decide))) (sq_nonneg _))
  have a := rpow_le_rpow pos z (by norm_num : (0:ℝ) ≤ 7/20)
  rw [← rpow_natCast_mul (by positivity : 0 ≤ 10^8*r.A*budget s t)] at a
  have b := a.trans (rpow_le_self_of_one_le (one_le_mul_of_one_le_of_one_le v (budget_pos u))
    (by norm_num))
  have c := mul_le_mul p.gap b (rpow_nonneg pos _) ap.le
  unfold toll
  have e : 10^480*10^8*r.A^2 ≤ s.q := by
    rw [← pow_add]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by norm_num : (1:ℝ) ≤ 10) (by decide)) (sq_nonneg _)).trans (factor_room r)
  calc
    _ ≤ 10^480*(r.A*(10^8*r.A*budget s t)) :=
      mul_le_mul_of_nonneg_left c (by positivity)
    _ = 10^480*10^8*r.A^2*budget s t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right e dp

set_option exponentiation.threshold 600 in
set_option maxRecDepth 8192 in
theorem Funds.shrink (p : Funds w r) (u : Span s (width s M)) (pos : 0 ≤ M)
    (le : M ≤ 10^8*w.e.C*(budget s (width s M))^2) {a : ℝ} (ap : 0 < a) :
    a*(volume s)^n w.e*exp (toll M) ≤ a*L s.J := by
  have cost := (p.charge u pos le).trans (priced u)
  unfold width at cost
  have z : 0 < volume s := by linarith only [vbig (s:=s)]
  rw [← log_le_log_iff (by positivity) (mul_pos ap (lp _)),
    log_mul (by positivity) (by positivity),log_mul ap.ne' (by positivity),log_pow,log_exp,
    log_mul ap.ne' (lp _).ne']
  linarith only [p.poly,cost,ll s.J,s.Jp]

end Low
end BabaiDiameter.LogLog
