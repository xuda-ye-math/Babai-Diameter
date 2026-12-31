import BabaiDiameter.LogLog.BridgeDirection

/-! The logarithmic weight for all labeled pairs of a finite family. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

def countLog (I : Type*) [Fintype I] (n : ℕ) := log ((Fintype.card I:ℝ)/n)

variable {d : ℕ} {I : Type*} [Fintype I] (v : I → E d) {n : ℕ}

def pairWeight (n : ℕ) (z : E d) :=
  (∑ i, ∑ j, exp (direction (v i-v j) z ^ 2/4)) / (n:ℝ)^2

def W (n : ℕ) (z : E d) := log (pairWeight v n z)

theorem countLog_nonneg (hn : 1 ≤ n) (hn' : n ≤ Fintype.card I) : 0 ≤ countLog I n := by
  apply log_nonneg
  rw [one_le_div (by exact_mod_cast hn : 0 < (n:ℝ))]
  exact_mod_cast hn'

theorem countLog_exp (hn : 1 ≤ n) (hn' : n ≤ Fintype.card I) :
    exp (2 * countLog I n) = (Fintype.card I:ℝ)^2 / (n:ℝ)^2 := by
  have p : 0 < (Fintype.card I : ℝ) := by exact_mod_cast hn.trans hn'
  have q : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [two_mul,exp_add,countLog,exp_log (div_pos p q),← sq,div_pow]

theorem pairWeight_lower (hn : 1 ≤ n) (hn' : n ≤ Fintype.card I) (z : E d) :
    exp (2 * countLog I n) ≤ pairWeight v n z := by
  rw [countLog_exp hn hn',pairWeight]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have e : (Fintype.card I:ℝ)^2 = ∑ _i : I, ∑ _j : I, (1:ℝ) := by simp [sq]
  rw [e]
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    one_le_exp_iff.mpr (by positivity)

theorem pairWeight_pos (hn : 1 ≤ n) (hn' : n ≤ Fintype.card I) (z : E d) :
    0 < pairWeight v n z := (exp_pos _).trans_le (pairWeight_lower v hn hn' z)

theorem W_exp (hn : 1 ≤ n) (hn' : n ≤ Fintype.card I) (z : E d) :
    exp (W v n z) = pairWeight v n z := exp_log (pairWeight_pos v hn hn' z)

theorem W_lower (hn : 1 ≤ n) (hn' : n ≤ Fintype.card I) (z : E d) :
    2 * countLog I n ≤ W v n z := by
  rw [← exp_le_exp,W_exp v hn hn']
  exact pairWeight_lower v hn hn' z

theorem W_nonneg (hn : 1 ≤ n) (hn' : n ≤ Fintype.card I) (z : E d) : 0 ≤ W v n z :=
  (mul_nonneg (by norm_num) (countLog_nonneg hn hn')).trans (W_lower v hn hn' z)

theorem pairWeight_int (n : ℕ) : Integrable (pairWeight v n) (stdGaussian (E d)) := by
  unfold pairWeight
  apply Integrable.div_const
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    direction_integrable (v i-v j)

theorem W_integrable (hn : 1 ≤ n) (hn' : n ≤ Fintype.card I) :
    Integrable (W v n) (stdGaussian (E d)) := by
  apply (pairWeight_int v n).mono'
    (Real.measurable_log.comp_aemeasurable (pairWeight_int v n).aemeasurable).aestronglyMeasurable
  refine ae_of_all _ fun z => ?_
  change ‖W v n z‖ ≤ pairWeight v n z
  rw [Real.norm_of_nonneg (W_nonneg v hn hn' _)]
  exact log_le_self (pairWeight_pos v hn hn' _).le

theorem pairWeight_mean (hn : 1 ≤ n) (hn' : n ≤ Fintype.card I) :
    (∫ z, pairWeight v n z ∂stdGaussian (E d)) ≤ √2 * exp (2 * countLog I n) := by
  unfold pairWeight
  rw [integral_div,countLog_exp hn hn',← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    direction_integrable (v i-v j))]
  have e : √2 * (Fintype.card I:ℝ)^2 = ∑ _i : I, ∑ _j : I, √2 := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  rw [e]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => direction_integrable (v i-v j))]
  exact Finset.sum_le_sum fun _ _ => direction_bound _

end BabaiDiameter.LogLog.Bridge
