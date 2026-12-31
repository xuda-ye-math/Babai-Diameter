import BabaiDiameter.LogLog.BridgeNeighbors

/-! Integrating the accepted likelihood ratios using orthogonal
invariance and Gaussian translation. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Orbit
variable {G : Type} [Group G] {d : ℕ} (s : Orbit G d)

def accepted (k : G) := s.rotated k ⁻¹' s.region s.T

def piece (k : G) := (s.accepted k).indicator (tilt (s.offset k))

theorem accepted_measurable (k : G) : MeasurableSet (s.accepted k) := by
  exact (s.region_closed s.T).measurableSet.preimage
    (show Measurable (s.rotated k) by unfold rotated; fun_prop)

theorem piece_integrable (k : G) : Integrable (s.piece k) (stdGaussian (E d)) :=
  (tilt_int _).indicator (s.accepted_measurable k)

theorem piece_nonneg (k : G) (z : E d) : 0 ≤ s.piece k z :=
  indicator_nonneg (fun _ _ => exp_nonneg _) z

theorem accepted_translate (k : G) (z : E d) :
    (s.accepted k).indicator (1:E d → ℝ) (z+s.offset k) =
      (s.region s.T).indicator (1:E d → ℝ) ((s.U k).symm z) := by
  have h : z + s.offset k ∈ s.accepted k ↔ (s.U k).symm z ∈ s.region s.T := by
    simp only [accepted,mem_preimage,rotated,add_sub_cancel_right]
  by_cases a : z+s.offset k ∈ s.accepted k
  · rw [indicator_of_mem a,indicator_of_mem (h.mp a)]
    rfl
  · rw [indicator_of_notMem a,indicator_of_notMem (mt h.mpr a)]

theorem piece_integral (k : G) :
    (∫ z, s.piece k z ∂stdGaussian (E d)) = (stdGaussian (E d)).real (s.region s.T) := by
  let F := (s.accepted k).indicator (1:E d → ℝ)
  have f : s.piece k = fun z => tilt (s.offset k) z * F z := by
    ext z
    unfold F piece
    rw [← indicator_mul_right]
    simp only [Pi.one_apply,mul_one]
  have a := translate (s.offset k) (measurable_one.indicator (s.accepted_measurable k))
  change (∫ z, F (z+s.offset k) ∂stdGaussian (E d)) =
    ∫ z, tilt (s.offset k) z * F z ∂stdGaussian (E d) at a
  rw [f,← a]
  unfold F
  simp_rw [s.accepted_translate]
  have i := (s.region_closed s.T).measurableSet
  rw [← integral_map (μ:=stdGaussian (E d)) (s.U k).symm.continuous.measurable.aemeasurable
    (measurable_one.indicator i).aestronglyMeasurable,stdGaussian_map,integral_indicator_one i]

theorem piece_lower {k : G} {z : E d} (hz : s.rotated k z ∈ s.region s.T)
    (b : -2*s.a^2*s.Λ ≤ s.score k z) :
    exp (-2*s.a^2*s.Λ) ≤ s.piece k z := by
  unfold piece
  rw [indicator_of_mem (show z ∈ s.accepted k from hz),s.tilt_score]
  exact exp_le_exp.mpr b

end Orbit

end BabaiDiameter.LogLog.Bridge
