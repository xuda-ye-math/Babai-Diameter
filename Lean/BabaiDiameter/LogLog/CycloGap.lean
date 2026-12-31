import BabaiDiameter.LogLog.CycloEstimate
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.Complex.ExponentialBounds

/-! An explicit separation from the closed unit disk for the largest root. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Polynomial Real

namespace Cyclo
variable {p d D : ℕ}

theorem sufficient_power (hd : 1 ≤ d) (large : 8*d^2 < p) :
    (d+d)^(d+d) * 2 ≤ p^d := by
  have two : 2 ≤ 2^d := Nat.le_self_pow (by omega) _
  apply (Nat.mul_le_mul_left _ two).trans
  rw [show (d+d)^(d+d) = ((d+d)^2)^d by rw [← pow_mul,two_mul],← mul_pow]
  apply Nat.pow_le_pow_left
  linarith only [large]

theorem gap_estimate {M : ℝ} (hd : 1 ≤ d) (le : d ≤ D)
    (low : 8*D^2 < p) (high : p ≤ 2*(8*D^2)) (big : 1 < M)
    (v : (p:ℝ)^d ≤ ((d+d:ℕ):ℝ)^(d+d) * (M^p)^((d+d)*(d+d))) :
    1 ≤ 1000 * (D:ℝ)^4 * log M := by
  have lo := sufficient_power hd
    (lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left le 2)) low)
  have l : ((d+d:ℕ):ℝ)^(d+d) * 2 ≤ (p:ℝ)^d := by exact_mod_cast lo
  have pos : 0 < ((d+d:ℕ):ℝ)^(d+d) := by positivity
  have lg := log_le_log (show (0:ℝ)<2 by norm_num) ((mul_le_mul_iff_right₀ pos).mp (l.trans v))
  rw [log_pow,log_pow] at lg
  have size : (d+d)*(d+d)*p ≤ 64 * D^4 := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add le le) (Nat.add_le_add le le)) high).trans
    exact le_of_eq (by ring)
  have sz : (((d+d)*(d+d):ℕ):ℝ) * (p:ℝ) ≤ 64 * (D:ℝ)^4 := by exact_mod_cast size
  linarith only [lg,mul_le_mul_of_nonneg_right sz (log_pos big).le,log_two_gt_d9]

end Cyclo

theorem root_gap {D : ℕ} (D2 : 2 ≤ D) (f : ℤ[X]) (mon : f.Monic)
    (irr : Irreducible f) (le : f.natDegree ≤ D) (M : ℝ) (big : 1 < M)
    (all : ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ M)
    (attain : ∃ z : ℂ, aeval z f = 0 ∧ ‖z‖ = M) :
    1 ≤ 1000*(D:ℝ)^4*Real.log M := by
  have d : 0 < f.natDegree := mon.natDegree_pos_of_not_isUnit irr.not_isUnit
  have pos : 0 < D := by omega
  obtain ⟨p,prime,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (8*D^2) (by positivity)
  have wide : f.natDegree ^ 2 < p-1 := by
    have := Nat.pow_le_pow_left le 2
    have : 0 < D^2 := by positivity
    omega
  exact Cyclo.gap_estimate d le lo hi big (Cyclo.gap_input mon irr big all attain prime wide)

end BabaiDiameter.LogLog
