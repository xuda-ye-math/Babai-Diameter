import BabaiDiameter.LogLog.BridgeProxyQuadratic

/-! Entropy change of measure for a positive, possibly unnormalized density. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Proxy

theorem young {p : ℝ} (hp : 0 < p) (x r : ℝ) :
    p*x ≤ p*log p + p*(r-1) + exp (x-r) := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (x-r-log p)) hp.le
  rw [exp_sub,exp_log hp,div_mul_cancel₀ _ hp.ne'] at h
  linarith only [h]

variable {ι : Type} {μ : Law ι}

theorem change_density {f : ι → ℝ} {r : ℝ}
    (bound : μ.ex (fun i => exp (f i)) ≤ exp r)
    (p : ι → ℝ) (pos : ∀ i, 0 < p i) :
    μ.ex (fun i => p i * f i) ≤ μ.ex (fun i => p i * log (p i)) + μ.ex p * (r-1) + 1 := by
  apply (μ.ex_mono (fun i => young (pos i) (f i) r)).trans
  simp only [Law.ex_add,Law.ex_mul_const,exp_sub,div_eq_mul_inv]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right bound
    (inv_nonneg.mpr (exp_nonneg r))).trans_eq (mul_inv_cancel₀ (exp_pos r).ne'))

variable [Fintype ι] {d : ℕ} {b : ι → E d} {q : ℝ}

theorem change (h : Proxy μ b q) (qp : 0 < q) (A : E d →L[ℝ] E d) (op : ‖A‖ ≤ 4)
    (p : ι → ℝ) (pos : ∀ i, 0 < p i) :
    μ.ex (fun i => p i * ‖A (b i)‖^2) ≤ 64*q*
      (μ.ex (fun i => p i * log (p i)) + μ.ex p * (hs2 A/32 - 1) + 1) := by
  have k := change_density (h.quadratic qp A op) p pos
  apply le_trans _ (mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 64*q))
  rw [← Law.ex_const_mul]
  exact le_of_eq (μ.ex_congr fun i => by field_simp)

end Proxy

end BabaiDiameter.LogLog.Bridge
