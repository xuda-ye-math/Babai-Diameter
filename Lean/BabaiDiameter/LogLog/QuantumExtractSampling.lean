import BabaiDiameter.LogLog.QuantumTwice

/-! Independent samples realize the mean bound for off-diagonal pairs.
A separate uniform bound suffices on the diagonal. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Extract

variable {Z : Type} {k : ℕ}

theorem independent (μ : Law Z) (F : Z → Z → ℝ) {i j : Fin k} (ne : i ≠ j) :
    (μ.iid (Fin k)).ex (fun x => F (x i) (x j)) = μ.ex (fun b => μ.ex (fun a => F b a)) := by
  rw [Law.iid,Law.ex_pi_update _ j]
  simp only [Function.update_self,Function.update_of_ne ne]
  exact Law.ex_pi_apply (A:=fun _ : Fin k => Z) (fun _ => μ) i (fun b => μ.ex (fun a => F b a))

theorem pair_bound (μ : Law Z) (F : Z → Z → ℝ) {d : ℝ} (dp : 0 < d)
    (diag : ∀ z ∈ μ.support, F z z ≤ d)
    (low : μ.ex (fun b => μ.ex (fun a => F b a)) / d ≤ 1/k) (i j : Fin k) :
    (μ.iid (Fin k)).ex (fun x => F (x i) (x j)) ≤ d/k + if i = j then d else 0 := by
  by_cases eq : i = j
  · subst j
    rw [ite_eq_left rfl]
    apply μ.ex_le_const_support (φ:=fun z => F z z) at diag
    exact (Law.ex_pi_apply (A:=fun _ : Fin k => Z) (fun _ => μ) i
      (fun z => F z z)).trans_le (diag.trans (le_add_of_nonneg_left (by positivity)))
  · rw [ite_eq_right eq,add_zero,independent μ F eq]
    exact ((div_le_iff₀ dp).mp low).trans_eq (by rw [one_div,div_eq_inv_mul])

theorem sample (μ : Law Z) (F : Z → Z → ℝ) {d : ℝ} (dp : 0 < d)
    (diag : ∀ z ∈ μ.support, F z z ≤ d) (pos : 1 ≤ k)
    (low : μ.ex (fun b => μ.ex (fun a => F b a)) / d ≤ 1/k) :
    ∃ x : Fin k → Z, (∀ i, x i ∈ μ.support) ∧
      (∑ i, ∑ j, F (x i) (x j)) ≤ 2*(k:ℝ)*d := by
  obtain ⟨x,hx,b⟩ := (μ.iid (Fin k)).exists_mem_le_ex (fun x => ∑ i, ∑ j, F (x i) (x j))
  refine ⟨x,Law.mem_support_pi.mp hx,b.trans ?_⟩
  simp only [Law.ex_sum]
  apply (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    pair_bound μ F dp diag low i j).trans_eq
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have p : 0 < (k:ℝ) := by exact_mod_cast pos
  field_simp
  ring

end Extract
end BabaiDiameter.LogLog.Quantum
