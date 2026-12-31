import BabaiDiameter.Transfer.Motion
import BabaiDiameter.Transfer.Endpoint

/-! With high probability both inputs of the principal commutator have
small motion on the projection. The same auxiliary weight bounds the two motions. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real

theorem Regime.motion_scale {k X : ℝ} (reg : Regime k X) :
    6 / radiusScale k X ≤ selectionError k * minorWeight k X ^ 2 := by
  have xp := reg.positive
  have qp := reg.scale_two
  apply le_trans _ (mul_le_mul_of_nonneg_right reg.inverse_le_error (sq_nonneg _))
  rw [one_div,← div_eq_inv_mul,div_le_div_iff₀ (by linarith) xp,
    minorWeight,← exp_nat_mul,Nat.cast_ofNat,radiusScale,← exp_add]
  have le : 6*X ≤ X^2 := by linarith only [xp,mul_le_mul_of_nonneg_right reg.large xp.le]
  apply le.trans
  rw [← log_le_iff_le_exp (by positivity),log_pow,Nat.cast_ofNat]
  linarith only [reg.log_pos,reg.parameter_bounds.1]

theorem bad_pair_probability {α : Type*} (μ : Law α) (f g : α → ℝ) {t b : ℝ} (tp : 0 < t)
    (le : (μ.ex fun x => f x ^ 2) + (μ.ex fun x => g x ^ 2) ≤ b*t^2) :
    μ.pr (fun x => t < f x ∨ t < g x) ≤ b := by
  classical
  apply le_of_mul_le_mul_right _ (pow_pos tp 2)
  rw [Law.pr_eq,← Law.ex_mul_const]
  apply le_trans _ le
  rw [← Law.ex_add]
  apply μ.ex_mono
  intro x
  split
  · next high =>
    rw [one_mul]
    exact high.elim
      (fun h => (pow_le_pow_left₀ tp.le h.le 2).trans (le_add_of_nonneg_right (sq_nonneg _)))
      (fun h => (pow_le_pow_left₀ tp.le h.le 2).trans (le_add_of_nonneg_left (sq_nonneg _)))
  rw [zero_mul]
  positivity

end BabaiDiameter
