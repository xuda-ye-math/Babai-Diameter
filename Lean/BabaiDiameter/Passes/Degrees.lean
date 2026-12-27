import BabaiDiameter.Passes.Step

/-! Two logarithmic reductions suffice to use the elementary factorial estimate. -/
set_option autoImplicit false
namespace BabaiDiameter.Passes
open Subgroup Layers Retention FactorAction
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {A B M P : Subgroup G} {V : BallSystem G} {S : Finset G}
  {X Y Z R t s : ℝ}
universe u

noncomputable def middle (X : ℝ) := 80*log X^2

theorem power_eight (big : 1 ≤ X) : log X^8 ≤ 8^8*X := by
  have a := Real.add_one_le_exp (log X/8)
  have le : log X/8 ≤ Real.exp (log X/8) := by linarith
  have t := pow_le_pow_left₀ (by linarith only [log_nonneg big] : 0 ≤ log X/8) le 8
  rw [← Real.exp_nat_mul,Nat.cast_ofNat,show 8*(log X/8) = log X by ring,
    Real.exp_log (by linarith : 0 < X)] at t
  linarith only [t]

theorem fourth (big : 10^20 ≤ X) : 40000*log X^4 ≤ X := by
  have e := power_eight (by linarith : 1 ≤ X)
  have f : (40000*log X^4)^2 ≤ X^2 := by
    linarith only [e,mul_le_mul_of_nonneg_right big (by linarith : 0 ≤ X),big]
  exact le_of_sq_le_sq f (by linarith)

theorem middle_upper (big : 10^20 ≤ X) (huge : 10^20 ≤ log X) : middle X ≤ 2*X := by
  have l := pow_le_pow_right₀ (by linarith : 1 ≤ log X) (show 2 ≤ 4 by decide)
  unfold middle
  linarith only [fourth big,l,big]

theorem start_small (huge : 10^20 ≤ log X) : (20*log (middle X)^2)^2 ≤ log X := by
  have b : 80 ≤ log X := by linarith
  have p : 1 ≤ middle X := by unfold middle; nlinarith only [b]
  have u : middle X ≤ log X^3 := by
    rw [pow_succ' _ 2]
    exact mul_le_mul_of_nonneg_right b (sq_nonneg _)
  have l := log_le_log (by linarith : 0 < middle X) u
  rw [log_pow,Nat.cast_ofNat] at l
  linarith only [pow_le_pow_left₀ (log_nonneg p) l 4,fourth huge,sq_nonneg (log (log X)^2)]

theorem last_step (big : 2 ≤ X) : 20*log (2*X)^2 ≤ middle X := by
  have e : log (2*X) ≤ 2*log X := by
    rw [Real.log_mul (by norm_num) (by linarith : X ≠ 0)]
    linarith only [log_le_log (by norm_num) big]
  unfold middle
  linarith only [pow_le_pow_left₀ (log_nonneg (by linarith : 1 ≤ 2*X)) e 2]

end BabaiDiameter.Passes
