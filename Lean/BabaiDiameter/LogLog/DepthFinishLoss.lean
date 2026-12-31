import BabaiDiameter.LogLog.DepthInitial

/-! Charge a fixed fraction of the initial log cardinality to each unit
of depth removed. The same allowance maintains the input mass for all
subsequent reductions. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth.Finish
open Real
variable {s : Scales} {k j : ℕ} {b x y z : ℝ}

theorem initial_loss (cost : (4:ℝ)^k ≤ s.P) (nn : 0 ≤ x) :
    x - x + k * (3/(log s.P)^9*x) ≤ (1/(log s.P)^6)*x := by
  have big : 3 ≤ log s.P := by linarith only [s.W_large,s.W_le_logP]
  have pos := s.Wp.trans_le s.W_le_logP
  have h := log_le_log (by positivity) cost
  rw [log_pow] at h
  have four : 1 ≤ log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat]
    linarith only [Vtlean.NonVN.half_le_log_two]
  have kl : (k:ℝ) ≤ log s.P :=
    (le_mul_of_one_le_right (Nat.cast_nonneg k) four).trans h
  have le : (k:ℝ)*3 ≤ (log s.P)^3 := by
    rw [pow_succ,sq]
    calc
      _ ≤ log s.P * log s.P := mul_le_mul kl big (by norm_num) pos.le
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith only [big])
  rw [sub_self,zero_add,← mul_assoc,mul_div_assoc']
  apply mul_le_mul_of_nonneg_right _ nn
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show (log s.P)^9 = (log s.P)^3 * (log s.P)^6 by ring]
  exact mul_le_mul_of_nonneg_right le (by positivity)

theorem available (nn : 0 ≤ x) (mass : b/s.W^5 ≤ x)
    (used : x-y + k*(3/(log s.P)^9*x) ≤ (1/(log s.P)^6)*x) :
    (1-1/(log s.P)^6)*x ≤ y ∧ b/(2*s.W^5) ≤ y := by
  have big : 2 ≤ log s.P := by linarith only [s.W_large,s.W_le_logP]
  have pos := s.Wp.trans_le s.W_le_logP
  have live : (1-1/(log s.P)^6)*x ≤ y := by
    linarith only [used,show 0 ≤ k*(3/(log s.P)^9*x) by positivity]
  have half : 1/(log s.P)^6 ≤ 1/2 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (big.trans (le_self_pow₀ (by linarith only [big]) (by decide)))
  refine ⟨live,?_⟩
  rw [show b/(2*s.W^5) = (1/2)*(b/s.W^5) by ring]
  calc
    _ ≤ (1/2)*x := mul_le_mul_of_nonneg_left mass (by norm_num)
    _ ≤ (1-1/(log s.P)^6)*x :=
      mul_le_mul_of_nonneg_right (by linarith only [half]) nn
    _ ≤ _ := live

theorem update (lt : j < k) (nn : 0 ≤ x) (sub : y ≤ x)
    (used : x-y + k*(3/(log s.P)^9*x) ≤ (1/(log s.P)^6)*x)
    (step : (1-3/(log s.P)^9)*y ≤ z) :
    x-z + j*(3/(log s.P)^9*x) ≤ (1/(log s.P)^6)*x := by
  have pos := s.Wp.trans_le s.W_le_logP
  have dec : (j:ℝ)+1 ≤ k := by exact_mod_cast lt
  have le := mul_le_mul_of_nonneg_right dec (show 0 ≤ 3/(log s.P)^9*x by positivity)
  have h := mul_le_mul_of_nonneg_left sub (show 0 ≤ 3/(log s.P)^9 by positivity)
  linarith only [used,step,le,h]

end BabaiDiameter.LogLog.Depth.Finish
