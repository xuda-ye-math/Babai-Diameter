import BabaiDiameter.LogLog.BridgePairs

/-! Expectation and upper tail of the logarithmic weight. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ} {I : Type*} [Fintype I] (v : I → E d) {n : ℕ}

theorem pairWeight_budget (hn : 1 ≤ n) (hn' : n ≤ Fintype.card I)
    (hj : log 2 ≤ countLog I n) :
    (∫ z, pairWeight v n z ∂stdGaussian (E d)) ≤ exp (3 * countLog I n) := by
  apply (pairWeight_mean v hn hn').trans
  rw [show 3 * countLog I n = countLog I n + 2 * countLog I n by ring,exp_add]
  apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
  have b := exp_le_exp.mpr hj
  rw [exp_log (by norm_num : (0:ℝ) < 2)] at b
  exact (sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩).trans b

theorem W_mean (hn : 1 ≤ n) (hn' : n ≤ Fintype.card I) (hj : log 2 ≤ countLog I n) :
    (∫ z, W v n z ∂stdGaussian (E d)) ≤ 4 * countLog I n := by
  have eq : (fun z => exp (W v n z)) = pairWeight v n := funext (W_exp v hn hn')
  have b := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => mem_univ _) (W_integrable v hn hn')
    (show Integrable (fun z => exp (W v n z)) _ by rw [eq]; exact pairWeight_int _ _)
  rw [eq] at b
  have k := exp_le_exp.mp (b.trans (pairWeight_budget v hn hn' hj))
  linarith only [k,countLog_nonneg hn hn']

end BabaiDiameter.LogLog.Bridge
