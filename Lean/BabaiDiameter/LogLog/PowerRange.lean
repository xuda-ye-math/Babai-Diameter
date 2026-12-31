import BabaiDiameter.LogLog.PowerTicketLimits
import BabaiDiameter.LogLog.OrderSingle

/-! Volume and centralizer bounds on a common interval of radii. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

namespace Powers
variable {r : Rates s} {f g v : ℝ} {k : ℕ}

open Screen
namespace Ticket
variable (p : Ticket r f g v k)
include p

theorem thin {H u : ℝ} (fh : f ≤ H) (up : 0 < u) (uk : u ≤ (k:ℝ)) :
    f/(k:ℝ)^20 ≤ H/(r.d.K*u) := by
  refine div_le_div₀ (p.fp.le.trans fh) fh (mul_pos (kpos (r:=r)) up) ?_
  exact (mul_le_mul p.Kk uk up.le p.pos.le).trans
    ((sq _).symm.le.trans (pow_le_pow_right₀ p.one (by decide)))

theorem fit {a b : ℝ} (ap : 0 < a) (room : (k:ℝ)^10*a ≤ b) :
    (height k)^6*(10*k*a) ≤ b := by
  rw [← mul_assoc,← mul_assoc]
  apply le_trans _ room
  apply mul_le_mul_of_nonneg_right _ ap.le
  have h := pow_le_pow_left₀ (by linarith only [p.toSize.wp])
    (p.height_le.trans p.wk) 6
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul h (by linarith only [p.big] : 10 ≤ (k:ℝ)) (by norm_num)
      (pow_nonneg p.pos.le _)) p.pos.le).trans ?_
  rw [← pow_succ,← pow_succ]
  exact pow_le_pow_right₀ p.one (by decide)

theorem pay (w : World s) {x : Stage s} (V : BallSystem x.f.Q)
    {a b : ℝ} (ap : 0 < a) (room : (k:ℝ)^10*a ≤ b)
    (short : V.sets b ⊆ x.f.V.sets ((s.P:ℝ)^100)) (fund : x.b ≤ f)
    (many : (k:ℝ)^80 ≤ f) (base : f ≤ log ((V.sets a).card:ℝ))
    (upper : log ((V.sets b).card:ℝ) ≤ log ((V.sets a).card:ℝ)+f/(10^15*k))
    (small : Thin V b (f/(k:ℝ)^20))
    (yes : Orders.Available (V.dilate (by positivity : 0 ≤ 4*a)) k f)
    (z : x.f.Q) (hz : z ∈ V.sets a) (nz : z ≠ 1) : r.Paid w x z (g/2) := by
  have high : 8*a ≤ b := (mul_le_mul_of_nonneg_right
    ((by linarith only [p.big] : 8 ≤ (k:ℝ)).trans
      (le_self_pow₀ p.one (by decide))) ap.le).trans room
  have med : (k:ℝ)^2*(4*a) ≤ b := by
    rw [← mul_assoc]
    apply le_trans _ room
    refine mul_le_mul_of_nonneg_right ?_ ap.le
    apply (mul_le_mul_of_nonneg_left (by linarith only [p.big] : 4 ≤ (k:ℝ)) (sq_nonneg _)).trans
    rw [← pow_succ]
    exact pow_le_pow_right₀ p.one (by decide)
  have long := Orders.long V ap many p.big base ((volume_mono V (by positivity) high).trans upper)
    (small.mono (by positivity) med p.test) yes z hz nz
  refine r.power_step w V ap.le (p.fit ap room) short le_rfl
    (upper.trans (add_le_add le_rfl (p.top base)))
    (small.mono ((by positivity : 0 ≤ 8*a).trans high) le_rfl
      (p.thin base (by linarith only [p.toSize.wp]) (p.height_le.trans p.wk)))
    (p.large' (many.trans base)) p.toSize hz (Nat.cast_le.mp long.le) ?_
  apply le_trans _ p.cheap
  exact add_le_add le_rfl (max_le_max (sub_le_sub (log_le_log (lt_of_lt_of_le (log_pos one_lt_two) (table_lower x.good)) fund) le_rfl) le_rfl)

end Ticket
end Powers
end BabaiDiameter.LogLog
