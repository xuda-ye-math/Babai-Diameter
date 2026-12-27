import BabaiDiameter.Density.Weight

/-! An orbit of exponential size cannot have every coordinate almost always zero. -/
set_option autoImplicit false
namespace BabaiDiameter.Density
open Real Finset
variable {I K : Type*} [Fintype I] [Fintype K] [Zero K] [DecidableEq K]

theorem cost_mean (μ : Law (I → K)) :
    μ.ex (fun f => log (cost f)) =
      (-32 * log (Fintype.card K)) * ∑ i, μ.pr (fun f => f i ≠ 0) := by
  have eq (f : I → K) : log (cost f) = ∑ i, log (weight (f i)) :=
    log_prod fun _ _ => (weight_pos _).ne'
  simp only [eq,log_weight]
  rw [μ.ex_sum univ (fun i f => -32 * log (Fintype.card K) * if f i ≠ 0 then 1 else 0),
    Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [μ.ex_const_mul,μ.pr_eq]

omit [Zero K] [DecidableEq K] in
theorem log_card_min [Nontrivial K] : 1/2 ≤ log (Fintype.card K) := by
  have h : 2 ≤ (Fintype.card K:ℝ) := by
    exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  exact Vtlean.NonVN.half_le_log_two.trans (log_le_log (by norm_num) h)

theorem coordinate [DecidableEq I] [Nonempty I] [Nontrivial K] (μ : Law (I → K))
    (flat : ∀ f, μ.mass f ≤ exp (-(Fintype.card I * log (Fintype.card K) / 1000))) :
    ∃ i, 1/10^7 < μ.pr (fun f => f i ≠ 0) := by
  have le := (entropy μ cost cost_pos flat).trans cost_total
  rw [cost_mean] at le
  by_contra! no
  have bd := sum_le_sum (s:=univ) (fun i _ => no i)
  rw [sum_const,card_univ,nsmul_eq_mul] at bd
  have q := log_card_min (K:=K)
  have step := mul_le_mul_of_nonneg_left bd (by linarith only [q] : 0 ≤ log (Fintype.card K))
  have a := mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))
  linarith only [a,step,le,show 0 < (Fintype.card I:ℝ) by positivity]

end BabaiDiameter.Density
