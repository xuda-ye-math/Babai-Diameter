import BabaiDiameter.LogLog.Segment

/-! The logarithmic rank bound and the reserve from the separation scale. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge.Segment
open Matrix Real
open scoped ComplexOrder MatrixOrder Classical commutatorElement

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}

namespace Loss

theorem base (a : Segment x) : log x.base ≤ s.W := by
  have vol : x.base ≤ s.a.Y := by
    refine le_trans ?_ (x.f.volume.trans s.XY)
    apply log_le_log (Nat.cast_pos.mpr (x.balls.positive zero_le_one))
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_le.mpr (Finset.card_le_univ _)
  apply (log_le_log a.bp vol).trans
  rw [s.logY]
  exact mul_le_of_le_one_right s.Wp.le (by linarith only [log_two_lt_d9])

theorem dimension (a : Segment x) : log (4*(Fintype.card a.I:ℝ)) ≤ 10*s.W := by
  have n : 0 < (Fintype.card a.I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have d := (le_mul_of_one_le_right n.le s.J1).trans a.rank
  have e := log_le_log n d
  rw [log_mul (exp_pos _).ne' a.bp.ne',log_exp] at e
  rw [log_mul (by norm_num) n.ne']
  linarith only [e,base a,s.W_large,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

theorem constant (w : World s) : 10^45*exp 600 ≤ s.q := by
  have m := log_le_log (by norm_num : (0:ℝ) < 2^3) (by norm_num : (2:ℝ)^3 ≤ 10)
  rw [log_pow,Nat.cast_ofNat] at m
  have e : exp 600 ≤ (10:ℝ)^400 := by
    rw [← le_log_iff_exp_le (by positivity),log_pow,Nat.cast_ofNat]
    linarith only [m,log_two_gt_d9]
  refine (mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ 10^45)).trans ?_
  rw [← pow_add]
  exact w.big (by decide)

theorem reserve (a : Segment x) (w : World s) :
    10^45*(Fintype.card a.I:ℝ)*(s.q*s.ℓ) ≤ x.base := by
  have n : 0 ≤ (Fintype.card a.I:ℝ) := Nat.cast_nonneg _
  have h := (mul_le_mul_of_nonneg_left s.Jlo n).trans a.rank
  apply le_of_mul_le_mul_left _ s.qp
  calc
    _ = 10^45*((Fintype.card a.I:ℝ)*(s.q^2*s.ℓ)) := by ring
    _ ≤ 10^45*(exp 600*x.base) := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (constant w) a.bp.le

end Loss
end BabaiDiameter.LogLog.Bridge.Segment
