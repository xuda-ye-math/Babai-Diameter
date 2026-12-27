import BabaiDiameter.Walk.Drift
import BabaiDiameter.Walk.Excess

/-! The tail of the principal component at the trial center. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real

theorem Regime.exception_scale {k X : ℝ} (reg : Regime k X) :
    216 * X * exp (2*X-X^3) * budgetCap k X ^ 2 ≤ 1 := by
  have xp := reg.positive
  have up : k * log X ≤ 4*X :=
    (mul_le_mul_of_nonneg_right reg.big.le reg.log_pos.le).trans
      ((sq (log X)).symm.le.trans reg.log_square)
  have cap : 10^41 * (k*log X) * log X ≤ 4*10^41*X^2 := by
    linarith only [mul_le_mul up (log_le_self xp.le) reg.log_pos.le (by positivity)]
  have very : 10^42 ≤ X := by
    by_contra! lt
    have a := log_le_log xp lt.le
    rw [log_pow,Nat.cast_ofNat] at a
    linarith only [a,reg.log_high,log_le_self (by norm_num : (0:ℝ) ≤ 10)]
  have cubic := mul_le_mul_of_nonneg_right very (sq_nonneg X)
  unfold budgetCap
  rw [← log_le_log_iff (by positivity) zero_lt_one,log_one,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by norm_num) xp.ne',log_exp,log_pow,log_exp,Nat.cast_ofNat]
  linarith only [log_le_self (by norm_num : (0:ℝ) ≤ 216), log_le_self xp.le,
    reg.large,cap,cubic,le_self_pow₀ reg.xpos (by decide : 2 ≠ 0)]

namespace FailedWindow.Selected
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : FailedWindow k X S v R A r} (s : h.Selected i j m)

theorem trial_size : l2Norm (v+s.trial) ≤ 3/2 * l2Norm v := by
  have le : l2Norm s.trial ≤ middleRadius X j * l2Norm v := s.trial_middle
  have cl := (h.critical.regime.middle_bounds s.cap.le).2.2
  exact (l2Norm_add_le _ _).trans
    (by linarith only [le,mul_le_mul_of_nonneg_right cl (l2Norm_nonneg v),l2Norm_nonneg v])

variable [IsSimpleGroup G]

theorem trial_tail :
    excess s.components.main (v+s.trial) (2*h.pair i (j+1) m) ≤
      18 * exp (2*X-X^3) := by
  classical
  let f := quadratic v (h.witness (i+1)) s.trial
  let C := h.pair i (j+1) m
  have le : s.principal.pr (fun g => 2*C < f g) ≤ 2 * exp (-(X^3)) := by
    have u := capped_tail s.cap_nonneg s.principal_cap (f:=f) s.major_le s.next_positive
    rwa [gridCap_succ, sub_add_cancel_left] at u
  let M := 9 * exp X ^ 2
  have bound (g : G) : f g ≤ M := by
    have l : displacement (v+s.trial) (g*h.witness (i+1)*g⁻¹) ≤ 3*exp X := by
      linarith only [displacement_trivial (v+s.trial) (g*h.witness (i+1)*g⁻¹),
        s.trial_size,h.critical.norm_le_exp]
    exact (pow_le_pow_left₀ (l2Norm_nonneg _) l 2).trans_eq (by unfold M; ring)
  change excess (signedOrbit s.principal (h.witness (i+1))) _ _ ≤ _
  rw [excess_orbit]
  have mp : 0 ≤ M := by unfold M; positivity
  apply le_trans (b := M * s.principal.pr (fun g => 2*C < f g))
  · rw [Law.pr_eq,← Law.ex_const_mul]
    exact Law.ex_mono _ fun g => positive_part_le (mul_nonneg (by norm_num) s.next_positive.le)
      mp (bound g)
  apply (mul_le_mul_of_nonneg_left le mp).trans_eq
  rw [sub_eq_add_neg,exp_add,show exp (2*X) = exp X ^ 2 by rw [two_mul,exp_add,sq]]
  unfold M
  ring

variable (small : selectionError k ≤ 1/100)
include small

theorem exception_small : 18 * exp (2*X-X^3) ≤ selectionError k * s.value := by
  have reg := h.critical.regime
  have xp := reg.positive
  have cp : 0 < budgetCap k X := exp_pos _
  have d : 1 ≤ budgetRadius k X S := by
    apply le_trans _ h.critical.budget_floor
    have hi : 1 ≤ k * log X := by linarith only [reg.parameter_bounds.1,reg.log_high]
    have e := add_one_le_exp ((10:ℝ)^18 * (k*log X))
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact le_trans (by linarith only [one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 10^18) hi]) e
  have val : (1/(2*budgetCap k X))^2 / 3 ≤ s.value := by
    apply le_trans _ (s.value_lower small)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply le_trans _ (h.pair_bounds s.depth (s.cap.le.trans (Nat.le_succ _))).1
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right d (by positivity)) _
  apply le_trans _ (mul_le_mul reg.inverse_le_error val (by positivity) reg.error_pos.le)
  field_simp
  rw [show X * (2-X^2) = 2*X-X^3 by ring]
  linarith only [reg.exception_scale]

theorem main_small :
    excess s.components.main (v+s.trial) (2*h.pair i (j+1) m) ≤ selectionError k * s.value :=
  s.trial_tail.trans (s.exception_small small)

end FailedWindow.Selected
end BabaiDiameter
