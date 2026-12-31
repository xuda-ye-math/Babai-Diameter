import BabaiDiameter.LogLog.PowerTicket

/-! Common margins for the detector and the single-element order estimate. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

namespace Powers
variable {r : Rates s} {f g v : ℝ} {k : ℕ}

namespace Ticket
variable (p : Ticket r f g v k)
include p

theorem one : 1 ≤ (k:ℝ) := by linarith only [p.big]
theorem pos : 0 < (k:ℝ) := zero_lt_one.trans_le p.one

theorem kv : (k:ℝ) ≤ v := (le_self_pow₀ p.one (by decide)).trans p.room

theorem lp : 10^30 ≤ log k := by
  linarith only [p.many,r.big (by decide : 43 ≤ 600)]

theorem square : (log k)^2 ≤ (k:ℝ) := by
  rw [← exp_log p.pos]
  rw [log_exp]
  exact pow_le_exp_of_large ((by norm_num [Nat.factorial] :
    (((2:ℕ)+1).factorial:ℝ) ≤ 10^30).trans p.lp)

theorem budget : r.A ≤ (k:ℝ) := by
  have t := mul_le_mul_of_nonneg_right p.lp (log_nonneg p.one)
  nlinarith only [p.many,p.square,p.lp,t]

def width (k : ℕ) := 1000*log k

theorem height_le : height k ≤ width k := by
  unfold height width
  linarith only [p.lp]

theorem wk : width k ≤ (k:ℝ) := by
  unfold width
  nlinarith only [p.square,p.lp]

theorem kwide : r.d.K ≤ width k := p.toSize.kw.trans p.height_le

theorem Kk : r.d.K ≤ (k:ℝ) := p.kwide.trans p.wk

omit p in
theorem kpos : 0 < r.d.K := by linarith only [r.d.large]

theorem wpos : 0 < width k := (kpos (r:=r)).trans_le p.kwide

theorem large {H : ℝ} (many : (k:ℝ)^80 ≤ H) : r.d.K*width k^2 ≤ H := by
  refine (mul_le_mul p.Kk (pow_le_pow_left₀ p.wpos.le p.wk 2) (sq_nonneg _) p.pos.le).trans ?_
  rw [← pow_succ']
  exact (pow_le_pow_right₀ p.one (by decide)).trans many

theorem large' {H : ℝ} (many : (k:ℝ)^80 ≤ H) : r.d.K*height k^2 ≤ H :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [p.toSize.wp]) p.height_le 2)
    (kpos (r:=r)).le).trans (p.large many)

end Ticket
end Powers
end BabaiDiameter.LogLog
