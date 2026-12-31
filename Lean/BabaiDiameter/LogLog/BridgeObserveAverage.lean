import BabaiDiameter.LogLog.BridgeObserveInduction

/-! The empirical bound with its entropy, discrepancy and variance terms separated. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Observation

namespace Source
variable {d : ℕ} {ι : Type} [Fintype ι] {μ : Law ι} {b : ι → E d} {q : ℝ}

variable (S : Source d) (B : Op d)

def price (q n : ℝ) (v : E d) :=
  64*q*(n*(‖v‖^2/2)) + 2*q*hs2 ((S.shift v).mean-B) + 4*q*tr (S.shift v).mean/n

theorem initial (q : ℝ) (u v : E d) {n : ℕ} (np : 0 < (n:ℝ)) :
    payoff q (penalty q n) u (S.accumulated B v 0 n) 1 (n*S.cost q (penalty q n) v) =
      (n:ℝ)^2 * (‖((S.shift v).mean-B) u‖^2 - S.price B q n v) + penalty q n := by
  have z : S.accumulated B v 0 n = (n:ℝ) • ((S.shift v).mean-B) := zero_add _
  rw [z,payoff,score,smul_apply,norm_smul,Real.norm_of_nonneg np.le,hs2_smul,log_one]
  unfold cost price penalty
  field_simp
  ring

theorem average (small : ‖B‖ ≤ 2) (v : ι → E d) (h : Proxy μ b q) (qp : 0 < q)
    (n : ℕ) (np : 1 ≤ n) :
    μ.ex (fun i => ‖((S.shift (v i)).mean-B) (b i)‖^2) ≤
      μ.ex (fun i => S.price B q n (v i)) := by
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr np
  have a := S.induction_bound B small v h qp p n 0 (by rw [norm_zero,zero_add])
    (fun _ => 1) (fun _ => zero_lt_one)
  simp only [S.initial B q _ _ p,Law.ex_add, Law.ex_const, Law.ex_const_mul,Law.ex_sub] at a
  apply sub_nonpos.mp
  exact nonpos_of_mul_nonpos_right (by linarith only [a]) (sq_pos_of_pos p)

end Source

end Observation

end BabaiDiameter.LogLog.Bridge
