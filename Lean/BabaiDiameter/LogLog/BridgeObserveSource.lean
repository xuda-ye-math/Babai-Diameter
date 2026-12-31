import BabaiDiameter.LogLog.BridgeObserveHeat

/-! A bounded positive operator measured at one Gaussian sample. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Observation

abbrev Op (d : ℕ) := E d →L[ℝ] E d

def tr {d : ℕ} (A : Op d) := LinearMap.trace ℝ (E d) A.toLinearMap

structure Source (d : ℕ) where
  get : E d → Op d
  cont : Continuous get
  bound : ∀ z, ‖get z‖ ≤ 2
  pos : ∀ z, (get z).IsPositive

namespace Source
variable {d : ℕ} (S : Source d)

def shift (v : E d) : Source d where
  get z := S.get (z+v)
  cont := S.cont.comp (by fun_prop)
  bound _ := S.bound _
  pos _ := S.pos _

def mean := ∫ z, S.get z ∂stdGaussian (E d)

theorem get_int : Integrable S.get (stdGaussian (E d)) :=
  (integrable_const (2:ℝ)).mono' S.cont.aestronglyMeasurable (ae_of_all _ S.bound)

theorem eval_applied (x : E d) : S.mean x = ∫ z, S.get z x ∂stdGaussian (E d) :=
  ContinuousLinearMap.integral_apply S.get_int x

theorem get_L2 (x : E d) : MemLp (fun z => S.get z x) 2 (stdGaussian (E d)) := by
  have c := S.cont
  apply MemLp.of_bound (by fun_prop) (2*‖x‖)
  refine ae_of_all _ fun z => ?_
  exact ((S.get z).le_opNorm x).trans (mul_le_mul_of_nonneg_right (S.bound z) (norm_nonneg _))

theorem square (x : E d) :
    (∫ z, ‖S.get z x‖^2 ∂stdGaussian (E d)) ≤ 2 * ⟪x,S.mean x⟫ := by
  have h := (S.get_L2 x).integrable (by norm_num : (1:ENNReal) ≤ 2)
  rw [S.eval_applied, ← integral_inner h, ← integral_const_mul]
  apply integral_mono (S.get_L2 x).norm.integrable_sq ((h.const_inner x).const_mul 2)
  intro z
  dsimp only
  rw [real_inner_comm]
  exact positive_square_le (by norm_num) (S.pos z) (S.bound z) x

end Source

end Observation

end BabaiDiameter.LogLog.Bridge
