import BabaiDiameter.LogLog.BridgeStrip
import Shared.Probability.Expectation

/-! Subgaussian proxies on finite laws, their images and second moments. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ} {ι : Type}

def Proxy (μ : Law ι) (b : ι → E d) (q : ℝ) :=
  ∀ h : E d, μ.ex (fun i => exp ⟪h, b i⟫) ≤ exp (q*‖h‖^2/2)

namespace Proxy

open ContinuousLinearMap
variable {μ : Law ι} {b : ι → E d} {q : ℝ}

theorem linear (h : Proxy μ b q) (qp : 0 ≤ q)
    (A : E d →L[ℝ] E d) {a : ℝ} (bound : ‖A‖ ≤ a) :
    Proxy μ (fun i => A (b i)) (a^2*q) := by
  intro x
  have l := (adjoint A).le_opNorm x
  rw [adjoint.norm_map] at l
  have k := l.trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
  simp_rw [← adjoint_inner_left]
  apply (h _).trans
  rw [exp_le_exp,mul_comm (a^2) q,mul_assoc,← mul_pow]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) k 2) qp) (by norm_num)

theorem inner_second (h : Proxy μ b q) (u : E d) :
    μ.ex (fun i => ⟪u,b i⟫^2) ≤ q*‖u‖^2 := by
  let v := q*‖u‖^2
  have mgf (t : ℝ) : μ.ex (fun i => exp (t*⟪u,b i⟫)) ≤ exp (t^2*v/2) := by
    have k := h (t • u)
    simp only [real_inner_smul_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at k
    exact k.trans_eq (by unfold v; congr 1; ring)
  have approx (t : ℝ) (ht : 0 < t) :
      μ.ex (fun i => ⟪u,b i⟫^2) ≤ v * exp (t^2*v/2) := by
    have le := μ.ex_mono (fun i => symmetric_exp (t * ⟪u,b i⟫))
    simp only [mul_pow,← neg_mul,Law.ex_add,Law.ex_const,Law.ex_const_mul] at le
    have neg := mgf (-t)
    rw [neg_sq] at neg
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ht)).mp
    linarith only [le,mgf t,neg,exp_step (t^2*v/2)]
  have hc : Continuous (fun t : ℝ => v * exp (t^2*v/2)) := by fun_prop
  have ht := tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi 0) (hc.tendsto 0)
  simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul,zero_div,exp_zero,mul_one,v] using
    ge_of_tendsto ht (Eventually.mono self_mem_nhdsWithin (fun t h => approx t h))

theorem second_sharp (h : Proxy μ b q) (A : E d →L[ℝ] E d) :
    μ.ex (fun i => ‖A (b i)‖^2) ≤ q*hs2 A := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  rw [← hs2_adjoint A,Strip.hs2_sum _ e,Finset.mul_sum]
  simp_rw [← e.sum_sq_inner_right (A _), ← adjoint_inner_left]
  rw [Law.ex_sum]
  exact Finset.sum_le_sum fun i _ => h.inner_second (adjoint A (e i))

end Proxy

end BabaiDiameter.LogLog.Bridge
