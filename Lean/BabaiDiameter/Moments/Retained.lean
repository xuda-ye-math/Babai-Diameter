import BabaiDiameter.Moments.Bias
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The price of observing a direction early is exponential only in the prefix length
and the original loss in the moment comparison. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
variable {α I : Type*} [Fintype I] {ν : Law (I → ℂ)} {μ : Law α} {v : α → I → ℂ}
  {δ E t : ℝ} {n r k R : ℕ}

theorem power_estimate {x : ℝ} (xp : 0 ≤ x) (m : ℕ) (bound : x ≤ 2^m) (r : ℕ) :
    x^r ≤ exp ((m:ℝ)*r) := by
  rw [mul_comm,exp_nat_mul]
  apply pow_le_pow_left₀ xp
  refine bound.trans ?_
  rw [← mul_one ((m:ℝ)),exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _

theorem retained_bound (h : Design ν) (c : Comparable μ v n t E) (eq : n=r+(k+1))
    (dp : 0 < δ)
    (near : (4-δ)*level μ v (fun _ => 1) ν 2 r (k+1) <
      level μ v (fun _ => 1) ν 2 (r+1) k) :
    correlation μ v (2*n) ≤ exp (2+6*r+4*E) * retained μ v (fun _ => 1) ν r k δ := by
  subst n
  let p := correlation μ v (2*(r+(k+1)))
  let a := retained μ v (fun _ => 1) ν r k δ
  have pp : 0 < p := c.positive
  have ap : 0 ≤ a := retained_nn _ _ _ _ _ _ _
  have lo : exp (-(2*E))*p^2 ≤ level μ v (fun _ => 1) ν 2 r (k+1) := by
    refine le_trans ?_ (c.level_bound h rfl)
    rw [mul_assoc (4^r)]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have up : level μ v (fun _ => 1) ν 3 r (k+1) ≤ exp (6*r)*p^3 := by
    apply le_trans (h.level_six _ _ _ _ _)
    have le := power_estimate (by norm_num : (0:ℝ) ≤ 36) 6 (by norm_num) r
    norm_num at le
    simpa only [residual,plain_eq,h.plain_second] using
      (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ p^3))
  have main : (exp (-(2*E))*p^2)^2 ≤ exp 2 * (exp (6*r)*p^3) * a := by
    apply le_trans (pow_le_pow_left₀ (by positivity) lo 2)
    apply le_trans (retained_mass _ _ _ h dp near)
    apply mul_le_mul_of_nonneg_right _ ap
    apply mul_le_mul _ up (level_nonneg _ _ _ _ _ _ _) (exp_pos _).le
    simpa using power_estimate (by norm_num : (0:ℝ) ≤ 4) 2 (by norm_num) 1
  have key : exp (-(2*E))^2 * exp (2+6*r+4*E) = exp 2 * exp (6*r) := by
    rw [sq,← exp_add,← exp_add,← exp_add]
    congr 1
    ring
  change p ≤ exp (2+6*r+4*E)*a
  apply le_of_mul_le_mul_left _ (by positivity : 0 < exp (-(2*E))^2*p^3)
  linarith only [main,congrArg (fun z => z*p^3*a) key]

end BabaiDiameter.Moments
