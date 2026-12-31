import BabaiDiameter.LogLog.QuantumCopies
import BabaiDiameter.LogLog.CycleMatrix
import BabaiDiameter.LogLog.OrderPairs

/-! Round the number of copies so that the dimension times the cycle logarithm is in range. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Orders
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Replication

theorem factor {K F : ℝ} (big : 10^30 ≤ K) {d t : ℕ} (dp : 1 ≤ d)
    (small : 10^8*(d:ℝ)*Real.log (2*K) ≤ F) (tl : 2 ≤ t) (tu : (t:ℝ) ≤ K) :
    ∃ n : ℕ, 0 < n ∧ F/10^5 ≤ ((d:ℝ)*n)*Real.log (2*t:ℝ) ∧
      ((d:ℝ)*n)*Real.log (2*t:ℝ) ≤ F/10^4 := by
  have tp : (2:ℝ) ≤ t := by exact_mod_cast tl
  have kp : 2 ≤ K := by linarith only [big]
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr dp
  have fp : 0 < F := (mul_pos (mul_pos (by norm_num) hp)
    (log_pos (by linarith only [kp] : 1 < 2*K))).trans_le small
  let u := (d:ℝ)*Real.log (2*t:ℝ)
  have up : 0 < u := mul_pos hp (log_pos (by linarith only [tp]))
  have h : 10^8*u ≤ F := by
    unfold u
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_left (log_le_log (by linarith only [tp])
      (mul_le_mul_of_nonneg_left tu (by norm_num))) (by positivity)).trans small
  let n := ⌈F/10^5/u⌉₊
  have lo : F/10^5 ≤ (n:ℝ)*u := (div_le_iff₀ up).mp (Nat.le_ceil _)
  have hi : (n:ℝ)*u ≤ F/10^5 + u := by
    apply (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
      (show 0 ≤ F/10^5/u by positivity)).le up.le).trans_eq
    rw [add_mul,div_mul_cancel₀ _ up.ne',one_mul]
  have eq : ((d:ℝ)*n)*Real.log (2*t:ℝ) = n*u := by unfold u; ring
  refine ⟨n,Nat.ceil_pos.mpr (by positivity),?_,?_⟩
  · rwa [eq]
  · rw [eq]
    linarith only [hi,h,fp]

end Replication

end BabaiDiameter.LogLog.Orders
