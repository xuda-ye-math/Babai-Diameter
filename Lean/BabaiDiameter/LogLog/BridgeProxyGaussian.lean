import BabaiDiameter.LogLog.BridgeProxyScalar

/-! The Gaussian comparison term in the eigenbasis of the left Gram operator. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Proxy
open ContinuousLinearMap
variable {d : ℕ} {A : E d →L[ℝ] E d}

theorem gram_entry (b : Strip.Diag (Strip.gram A)) (i : Fin d) :
    b.val i = ‖adjoint A (b.b i)‖^2 := by
  rw [← real_inner_self_eq_norm_sq,adjoint_inner_left]
  change _ = ⟪b.b i,Strip.gram A (b.b i)⟫
  rw [b.eig,real_inner_smul_right,b.b.inner_eq_ite,ite_eq_left rfl,mul_one]

theorem gram_range (b : Strip.Diag (Strip.gram A)) (op : ‖A‖ ≤ 4) (i : Fin d) :
    0 ≤ b.val i ∧ b.val i ≤ 16 := by
  rw [gram_entry b i]
  have h := (adjoint A).le_opNorm (b.b i)
  rw [adjoint.norm_map, b.b.orthonormal.1 i, mul_one] at h
  exact ⟨sq_nonneg _,(pow_le_pow_left₀ (norm_nonneg _) (h.trans op) 2).trans_eq (by norm_num)⟩

theorem gram_product (b : Strip.Diag (Strip.gram A)) :
    (∫ z, exp (‖adjoint A z‖^2/64) ∂stdGaussian (E d)) = ∏ i, scalarMoment (b.val i) := by
  have eq (x : Fin d → ℝ) (i : Fin d) : ⟪b.b i,∑ j, x j • b.b j⟫ = x i := by
    rw [inner_sum]
    simp [real_inner_smul_right,b.b.inner_eq_ite]
  rw [stdGaussian_eq_map_pi_orthonormalBasis b.b,
    integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop)]
  simp_rw [b.gram_formula,eq,Finset.sum_div,exp_sum]
  exact integral_fintype_prod_eq_prod (fun i x => exp (b.val i*x^2/64))

theorem gram_int_bound (op : ‖A‖ ≤ 4) :
    Integrable (fun z => exp (‖adjoint A z‖^2/64)) (stdGaussian (E d)) ∧
      (∫ z, exp (‖adjoint A z‖^2/64) ∂stdGaussian (E d)) ≤ exp (hs2 A/32) := by
  let b := Strip.diagonalize (Strip.gram_sym A)
  have l (i : Fin d) : 0 < scalarMoment (b.val i) :=
    zero_lt_one.trans_le (scalar_lower (gram_range b op i).1 (gram_range b op i).2)
  constructor
  · by_contra ni
    exact (Finset.prod_pos (fun i _ => l i)).ne'
      ((gram_product b).symm.trans (integral_undef ni))
  rw [gram_product b, ← hs2_adjoint A,Strip.hs2_sum _ b.b, Finset.sum_div, exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => (l i).le) fun i _ => ?_
  rw [← gram_entry b]
  exact scalar_bound (gram_range b op i).1 (gram_range b op i).2

end Proxy

end BabaiDiameter.LogLog.Bridge
