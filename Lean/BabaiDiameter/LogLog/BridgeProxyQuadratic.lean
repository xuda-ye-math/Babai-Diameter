import BabaiDiameter.LogLog.BridgeProxyGaussian

/-! Gaussian linearization of the exponential quadratic moment. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Proxy
open ContinuousLinearMap
variable {d : ℕ} {q : ℝ}

theorem linear_moment (v : E d) :
    (∫ z, exp ⟪v,z⟫ ∂stdGaussian (E d)) = exp (‖v‖^2/2) := by
  have h := tilt_mass v
  unfold tilt at h
  simp_rw [exp_sub] at h
  rw [integral_div,div_eq_iff (exp_pos _).ne',one_mul] at h
  exact h

theorem linear_int (v : E d) :
    Integrable (fun z => exp ⟪v,z⟫) (stdGaussian (E d)) := by
  by_contra ni
  exact (exp_pos _).ne' ((linear_moment v).symm.trans (integral_undef ni))

theorem linear_scale (qp : 0 < q) (v : E d) :
    ‖(√(32*q))⁻¹ • v‖^2/2 = ‖v‖^2/(64*q) := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,sq_sqrt (by positivity)]
  ring

variable {ι : Type} [Fintype ι] {μ : Law ι} {b : ι → E d}

theorem quadratic (h : Proxy μ b q) (qp : 0 < q) (A : E d →L[ℝ] E d) (op : ‖A‖ ≤ 4) :
    μ.ex (fun i => exp (‖A (b i)‖^2/(64*q))) ≤ exp (hs2 A / 32) := by
  let v (i : ι) := (√(32*q))⁻¹ • A (b i)
  have bound (z : E d) : μ.ex (fun i => exp ⟪v i,z⟫) ≤ exp (‖adjoint A z‖^2/64) := by
    have k := h ((√(32*q))⁻¹ • adjoint A z)
    rw [mul_div_assoc, linear_scale qp] at k
    simp only [real_inner_smul_left,adjoint_inner_left] at k
    unfold v
    simp_rw [real_inner_comm z,real_inner_smul_right]
    apply k.trans_eq
    congr 1
    field_simp
  have eq (i : ι) : exp (‖A (b i)‖^2/(64*q)) =
      ∫ z, exp ⟪v i,z⟫ ∂stdGaussian (E d) := by
    rw [linear_moment,linear_scale qp]
  have ig (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) :=
    (linear_int (v i)).const_mul (μ.mass i)
  rw [Law.ex_eq_sum_mass]
  simp_rw [eq,← integral_const_mul]
  rw [← integral_finsetSum _ ig]
  exact (integral_mono (integrable_finsetSum _ ig) (gram_int_bound op).1
    (fun z => (μ.ex_eq_sum_mass _).symm.le.trans (bound z))).trans (gram_int_bound op).2

end Proxy

end BabaiDiameter.LogLog.Bridge
