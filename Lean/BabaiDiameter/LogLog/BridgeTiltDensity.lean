import BabaiDiameter.LogLog.BridgeTiltMaximum

/-! Normalize the maximizing weights and control every atom. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Tilting
variable {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
  (a : κ → ι → E d) {K τ : ℝ}

omit [Fintype ι] in
theorem weight_pos (τ : ℝ) (m : κ → E d) (i : ι) : 0 < weight a τ m i := exp_pos _

omit [Fintype ι] in
theorem weight_le (tp : 0 < τ) (m : κ → E d) (i : ι) : weight a τ m i ≤ 1 :=
  exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)) tp.le)

theorem total_lower (bound : ∀ i, ∑ j, ‖a j i‖^2 ≤ K) (tp : 0 < τ)
    {m : κ → E d} (best : ∀ y, total a τ y ≤ total a τ m) :
    (Fintype.card ι:ℝ)*exp (-(K/τ)) ≤ total a τ m := by
  have b : ∑ _i : ι, exp (-(K/τ)) ≤ total a τ 0 := by
    refine Finset.sum_le_sum (fun i _ => exp_le_exp.mpr ?_)
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (neg_le_neg ((sqDist_zero a i).trans_le (bound i))) tp.le
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using b.trans (best 0)

variable [Nonempty ι]

theorem total_pos (τ : ℝ) (m : κ → E d) : 0 < total a τ m :=
  Finset.sum_pos (fun i _ => weight_pos a τ m i) Finset.univ_nonempty

def law (τ : ℝ) (m : κ → E d) : Law ι :=
  Law.ofMass (fun i => weight a τ m i / total a τ m)
    (fun i => (div_pos (weight_pos a τ m i) (total_pos a τ m)).le) (by
      rw [← Finset.sum_div]
      exact div_self (total_pos a τ m).ne')

theorem mass (τ : ℝ) (m : κ → E d) (i : ι) :
    (law a τ m).mass i = weight a τ m i / total a τ m :=
  Law.mass_ofMass _ _ _ _

theorem mass_bound (bound : ∀ i, ∑ j, ‖a j i‖^2 ≤ K) (tp : 0 < τ)
    {m : κ → E d} (best : ∀ y, total a τ y ≤ total a τ m) (i : ι) :
    0 < (law a τ m).mass i ∧
      (law a τ m).mass i ≤ exp (K/τ)/(Fintype.card ι:ℝ) := by
  have n : 0 < (Fintype.card ι:ℝ) := by positivity
  rw [mass]
  refine ⟨div_pos (weight_pos a τ m i) (total_pos a τ m), ?_⟩
  rw [div_le_div_iff₀ (total_pos _ _ _) n]
  have h := mul_le_mul_of_nonneg_left (total_lower a bound tp best) (exp_nonneg (K/τ))
  rw [mul_left_comm,← exp_add,add_neg_cancel,exp_zero,mul_one] at h
  exact (mul_le_of_le_one_left n.le (weight_le a tp m i)).trans h

end Tilting

end BabaiDiameter.LogLog.Bridge
