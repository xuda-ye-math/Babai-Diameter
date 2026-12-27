import BabaiDiameter.Conclusion.Savings

/-! Explicit finite forms of the first and second centralizer estimates. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real Matrix

noncomputable def firstLoss (X H d : ℝ) := H/(log X)^6+d
noncomputable def secondLoss (X H d : ℝ) :=
  H/(log X)^6 + (log X)^6*(1+d/(log X)^24)

namespace Savings
variable {k X K F H d : ℝ} (a : Savings k X K F)
include a

theorem first (hn : 0 ≤ H) (dn : 0 ≤ d)
    (dim : d*(k*log X) ≤ 300001*H*allowance X) :
    F*firstLoss X H d ≤ H/(K*(1+12*log (log X))) := by
  have kp := a.Kpos
  have lp := a.reg.loglog_nonneg
  rw [firstLoss,le_div_iff₀ (by positivity)]
  linarith only [a.dimension hn dn dim,a.common hn a.reg.first_width,hn]

theorem second_factor (hn : 0 ≤ H) (dh : d ≤ H)
    (hi : (log X)^12 ≤ 3*H) :
    secondLoss X H d ≤ 5*(H/(log X)^6) := by
  have lp := a.reg.log_pos
  have step : d/(log X)^24 ≤ H/(log X)^12 :=
    (div_le_div_of_nonneg_right dh (by positivity)).trans
      (div_le_div_of_nonneg_left hn (by positivity) (pow_le_pow_right₀
        (by linarith only [a.reg.log_high]) (by decide : 12 ≤ 24)))
  have cap : 1+d/(log X)^24 ≤ 4*H/(log X)^12 := by
    apply le_trans (add_le_add_right step 1)
    rw [← le_sub_iff_add_le,← sub_div,le_div_iff₀ (by positivity)]
    linarith only [hi]
  have eq : (log X)^6*(4*H/(log X)^12) = 4*(H/(log X)^6) := by field_simp
  unfold secondLoss
  linarith only [mul_le_mul_of_nonneg_left cap (pow_nonneg lp.le 6),eq]

theorem second (hn : 0 ≤ H) (dh : d ≤ H)
    (hi : (log X)^12 ≤ 3*H) :
    F*secondLoss X H d ≤ H/(K*(1+4*log X)) := by
  have lp := a.reg.log_pos
  have kp := a.Kpos
  have fp := a.Fpos
  rw [le_div_iff₀ (by positivity)]
  have le : 1+4*log X ≤ 5*log X := by linarith only [a.reg.log_high]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (a.second_factor hn dh hi) fp.le) (by positivity))
  linarith only [a.common hn le,hn]

end Savings

structure Counts {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (M : G → Matrix (Fin d) (Fin d) ℂ) (v : G → ℝ) (k X H c F : ℝ) : Prop where
  gap : minCoeff M (dispBall v (radiusScale k X^32)) ≤ 1-c
  first : SparseCentralizers (dispBall v (radiusScale k X^20)) (F*firstLoss X H d)
  second : minCoeff M (dispBall v (radiusScale k X^10)) ≤ 1/(log X)^12 →
    SparseCentralizers (dispBall v (radiusScale k X^8)) (F*secondLoss X H d)

end BabaiDiameter
