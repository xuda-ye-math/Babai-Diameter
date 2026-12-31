import BabaiDiameter.LogLog.PowerTicketCost

/-! A single upper bound for short centralizers suffices in both applications. -/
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

theorem plateau : √(f*g) ≤ f/(k:ℝ)^20 := by
  have pos := p.pos
  have fp := p.fp
  rw [sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have le := pow_le_pow_right₀ p.one (by decide : 20*2 ≤ 400)
  rw [div_pow,← pow_mul,sq f, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (p.small.trans (div_le_div_of_nonneg_left fp.le
    (pow_pos pos _) le)) fp.le

set_option maxRecDepth 8192 in
theorem floors : 2*max g (f/v^2) ≤ f/(k:ℝ)^20 := by
  have cut : 2*(k:ℝ)^20 ≤ (k:ℝ)^400 := by
    refine (mul_le_mul_of_nonneg_right (by linarith only [p.big] : 2 ≤ (k:ℝ))
      (pow_nonneg p.pos.le _)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ p.one (by decide)
  have floor : f/v^2 ≤ f/(k:ℝ)^400 :=
    div_le_div_of_nonneg_left p.fp.le (pow_pos p.pos _) ((pow_le_pow_right₀ p.one
      (by decide : 400 ≤ 10000)).trans (p.room.trans (le_self_pow₀ (p.one.trans p.kv) (by decide))))
  apply (mul_le_mul_of_nonneg_left (max_le p.small floor) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [←mul_div_assoc,div_le_div_iff₀ (pow_pos p.pos _) (pow_pos p.pos _)]
  linarith only [mul_le_mul_of_nonneg_left cut p.fp.le]

theorem spread : f/√v ≤ f/(10^15*k) := by
  apply div_le_div_of_nonneg_left p.fp.le (mul_pos (by norm_num) p.pos)
  have le : 10^15*(k:ℝ) ≤ (k:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [p.big]) p.pos.le
  refine le.trans (le_sqrt_of_sq_le ?_)
  rw [← pow_mul]
  exact (pow_le_pow_right₀ p.one (by decide)).trans p.room

theorem test : f/(k:ℝ)^20 ≤ f/(10^15*k) := by
  apply div_le_div_of_nonneg_left p.fp.le (mul_pos (by norm_num) p.pos)
  apply le_trans _ (pow_le_pow_right₀ p.one (by decide : 2 ≤ 20))
  rw [sq]
  exact mul_le_mul_of_nonneg_right (by linarith only [p.big]) p.pos.le

theorem top {H : ℝ} (fh : f ≤ H) : f/(10^15*k) ≤ H/1000 :=
  div_le_div₀ (p.fp.le.trans fh) fh (by norm_num) (by linarith only [p.one])

end Ticket
end Powers
end BabaiDiameter.LogLog
