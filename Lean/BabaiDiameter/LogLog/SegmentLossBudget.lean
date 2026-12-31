import BabaiDiameter.LogLog.SegmentLossRank

/-! Numerical loss at the weak and strong separation thresholds. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge.Segment
open Matrix Real
open scoped ComplexOrder MatrixOrder Classical commutatorElement

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}

namespace Loss

theorem weak (a : Segment x) (w : World s) :
    10^40*(Fintype.card a.I:ℝ)*(1+log (1/(1/s.W^2))) + x.base/s.W^4 ≤ x.base/100 := by
  rw [one_div_one_div,log_pow,Nat.cast_ofNat,s.logW]
  have a₁ : 1+2*s.ℓ ≤ 3*(s.q*s.ℓ) := by
    linarith only [s.ℓ1,le_mul_of_one_le_left s.ℓp.le s.q1]
  have h := mul_le_mul_of_nonneg_left a₁ (show 0 ≤ 10^40*(Fintype.card a.I:ℝ) by positivity)
  have n := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card a.I))
    (mul_nonneg s.qp.le s.ℓp.le)
  have t : 200 ≤ s.W^4 := (by linarith only [s.W_large] : 200 ≤ s.W).trans
    (le_self_pow₀ s.W1 (by decide))
  have loss := div_le_div_of_nonneg_left a.bp.le (by norm_num : (0:ℝ) < 200) t
  linarith only [loss,reserve a w,h,n]

theorem strong (a : Segment x) (w : World s) :
    10^40*(Fintype.card a.I:ℝ)*(1+log (1/(1/16))) + x.base/s.W^4 ≤
      x.base/(2*(s.q*s.ℓ)) := by
  have p := mul_pos s.qp s.ℓp
  have n := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card a.I)) p.le
  have c : 1+log (1/(1/16)) ≤ 16 := by
    rw [one_div_one_div]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]
  have main : 10^40*(Fintype.card a.I:ℝ)*(1+log (1/(1/16))) ≤ x.base/(4*(s.q*s.ℓ)) := by
    rw [le_div_iff₀ (by positivity)]
    have e := mul_le_mul_of_nonneg_left c n
    linarith only [reserve a w,e,n]
  have e : s.q*s.ℓ ≤ s.W^2 := by
    rw [sq]
    exact mul_le_mul (s.q_le.trans s.ℓ_le) s.ℓ_le s.ℓp.le s.Wp.le
  have f : 4 ≤ s.W^2 := (by linarith only [s.W_large] : 4 ≤ s.W).trans
    (le_self_pow₀ s.W1 (by decide))
  have t : 4*(s.q*s.ℓ) ≤ s.W^4 :=
    (mul_le_mul f e p.le (sq_nonneg _)).trans_eq (by ring)
  refine (add_le_add main (div_le_div_of_nonneg_left a.bp.le (by positivity) t)).trans_eq ?_
  ring

end Loss
end BabaiDiameter.LogLog.Bridge.Segment
