import BabaiDiameter.LogLog.Cutoff

/-! Push forward the squares of a vector, taking the nonnegative root
on each fibre. The target needs no choice of coset representatives. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Matrix Finset Real
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

open Classical in
def fibre (f : I → J) (u : I → ℝ) (j : J) : ℝ :=
  l2Norm (fun i => if f i = j then u i else 0)

namespace fibre
variable (f : I → J) (u v : I → ℝ)

omit [Fintype J] in
theorem nonneg (j : J) : 0 ≤ fibre f u j := l2Norm_nonneg _

omit [Fintype J] in
theorem square [DecidableEq J] (j : J) :
    fibre f u j ^ 2 = ∑ i ∈ univ with f i = j, u i ^ 2 := by
  rw [fibre,l2Norm_sq_real,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : f i = j <;> simp [h]

theorem norm : l2Norm (fibre f u) = l2Norm u := by
  classical
  apply (sq_eq_sq₀ (l2Norm_nonneg _) (l2Norm_nonneg _)).mp
  simp only [l2Norm_sq_real,square]
  exact sum_fiberwise univ f (fun i => u i ^ 2)

omit [Fintype J] in
theorem contract_at (j : J) :
    |fibre f u j - fibre f v j| ≤ fibre f (u-v) j := by
  classical
  unfold fibre
  apply (abs_l2Norm_sub_l2Norm_le _ _).trans_eq
  congr 1
  funext i
  by_cases h : f i = j <;> simp [h]

theorem contract : l2Norm (fibre f u - fibre f v) ≤ l2Norm (u-v) := by
  apply le_of_sq_le_sq _ (l2Norm_nonneg _)
  conv_rhs => rw [← norm f]
  rw [l2Norm_sq_real,l2Norm_sq_real]
  apply sum_le_sum
  intro j _
  rw [Pi.sub_apply,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (contract_at f u v j) 2

omit [Fintype K] in
theorem comp (g : J → K) : fibre g (fibre f u) = fibre (g ∘ f) u := by
  classical
  funext k
  apply (sq_eq_sq₀ (nonneg ..) (nonneg ..)).mp
  simp only [square,Function.comp_apply]
  conv_lhs => arg 2; ext j; rw [sum_filter]
  rw [sum_comm,sum_filter (fun i => g (f i) = k)]
  apply sum_congr rfl
  intro i _
  simp only [sum_ite_eq,mem_filter,mem_univ,true_and]

omit [Fintype J] in
theorem support {j : J} (h : fibre f u j ≠ 0) : ∃ i, f i = j ∧ u i ≠ 0 := by
  by_contra! hn
  apply h
  rw [fibre,l2Norm_eq_zero]
  funext i
  split
  · exact hn i (by assumption)
  · rfl

omit [Fintype J] in
theorem change (e : Equiv.Perm I) (d : Equiv.Perm J) (eq : ∀ i, f (e i) = d (f i)) :
    fibre f (u ∘ e) = fibre f u ∘ d := by
  classical
  funext j
  simp only [Function.comp_apply,fibre]
  rw [← l2Norm_comp_equiv (fun i => if f i = d j then u i else 0) e]
  simp only [Function.comp_def,eq,Equiv.apply_eq_iff_eq]

end fibre
end BabaiDiameter.LogLog
