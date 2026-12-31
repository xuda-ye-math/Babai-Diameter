import BabaiDiameter.LogLog.BridgeVolumeTangent

/-! Trace control for each admissible local chart. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ} {N : Scale} {ε : ℝ} {A T : E d →L[ℝ] E d}

theorem GoodDerivative.trace (h : GoodDerivative N ε A) :
    ε * LinearMap.trace ℝ (E d) A.toLinearMap ≤ N.J := by
  obtain ⟨he,e1,T,pos,b,eq⟩ := h
  have m : 50000*N.J/log N.R ≤ N.J/2 := by
    rw [div_le_iff₀ N.log_pos]
    linarith only [mul_le_mul_of_nonneg_left N.log_large N.Jp.le,N.Jp]
  exact (Volume.response_trace he pos eq).trans
    ((mul_le_mul_of_nonneg_left (b.trans m) (by positivity : 0 ≤ 1+ε)).trans
      (by linarith only [mul_le_mul_of_nonneg_right e1 N.Jp.le]))

end BabaiDiameter.LogLog.Bridge
