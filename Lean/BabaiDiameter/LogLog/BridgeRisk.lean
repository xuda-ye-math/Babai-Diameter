import BabaiDiameter.LogLog.BridgeComparison
import Mathlib.Analysis.Convex.Integral

/-! Comparison of the distance risk for the free endpoint with the
center and variance of the conditioned endpoint. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

theorem free_L2 (r : ℝ) (z : E d) : MemLp (fun y => y) 2 (free r z) := by
  unfold free
  rw [memLp_map_measure_iff (by fun_prop) (Measurable.aemeasurable (by fun_prop))]
  exact (memLp_const z).add (IsGaussian.memLp_two_id.const_smul r)

theorem free_mean (r : ℝ) (z : E d) : (∫ y, y ∂free r z) = z := by
  have i : Integrable (fun y => r • y) (stdGaussian (E d)) := IsGaussian.integrable_fun_id.smul r
  rw [free_integral (by fun_prop),integral_add (integrable_const _) i, integral_const,probReal_univ,
    one_smul,integral_smul,integral_id_stdGaussian,smul_zero,add_zero]

theorem free_second (r : ℝ) (z u : E d) :
    (∫ y, ‖y-u‖^2 ∂free r z) = d*r^2 + ‖u-z‖^2 := by
  have h := norm_variance (free_L2 r z) u
  dsimp only at h
  rw [free_mean] at h
  rw [h,free_integral (by fun_prop)]
  simp_rw [add_sub_cancel_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rw [integral_const_mul,gaussian_norm,norm_sub_rev z u,mul_comm]

namespace Region

variable (s : Region d)

def risk (r : ℝ) (z : E d) : ℝ := ∫ y, Metric.infDist y s.carrier ^ 2 ∂free r z

theorem mean_mem {r : ℝ} (hr : 0 < r) (x : E d) : s.mean r x ∈ s.carrier := by
  have := s.probability hr x
  exact s.cv.integral_mem s.closed (s.in_region r x) (s.int hr x)

theorem dominates {y u : E d} (hu : u ∈ s.carrier) :
    Metric.infDist y s.carrier ^ 2 ≤ ‖y-u‖^2 := by
  rw [← dist_eq_norm]
  exact pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem hu) _

theorem risk_int (r : ℝ) (z : E d) :
    Integrable (fun y => Metric.infDist y s.carrier ^ 2) (free r z) := by
  obtain ⟨u,hu⟩ := s.inside.mono interior_subset
  apply ((free_L2 r z).sub (memLp_const u)).norm.integrable_sq.mono'
    ((Metric.continuous_infDist_pt _).pow 2).aestronglyMeasurable
  refine ae_of_all _ fun y => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact s.dominates hu

theorem risk_bound {r : ℝ} (hr : 0 < r) (x z : E d) :
    s.risk r z ≤ d*r^2 + ‖s.mean r x-z‖^2 := by
  rw [← free_second]
  exact integral_mono (s.risk_int r z)
    (show Integrable (fun y => ‖y-s.mean r x‖^2) (free r z) from
      ((free_L2 r z).sub (memLp_const _)).norm.integrable_sq) (fun _ => s.dominates (s.mean_mem hr x))

def Good (C : ℝ) : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ x z : E d, s.risk r z ≤ d*r^2 + s.score r x z + C * (d*r^2)

theorem initial : s.Good 1 := by
  intro r hr x z
  unfold score
  have v : s.spread r x ≤ d*r^2 := s.trace_bound hr x
  linarith only [s.risk_bound hr x z,v]

theorem Good.mono {s : Region d} {C D : ℝ} (h : s.Good C) (le : C ≤ D) : s.Good D := by
  intro r hr x z
  exact (h r hr x z).trans (add_le_add_right (mul_le_mul_of_nonneg_right le (by positivity)) _)

end Region

namespace Split
variable (c : Split) (s : Region d)

theorem free_risk (x z : E d) :
    Integrable (fun p => s.risk c.t (z+c.h • p.2)) (c.draws s x) ∧
      (∫ p, s.risk c.t (z+c.h • p.2) ∂c.draws s x) = s.risk c.r z := by
  have := s.probability c.rp x
  obtain ⟨hi,he⟩ := c.free_step z (s.risk_int c.r z)
    ((Metric.continuous_infDist_pt _).pow 2).measurable
  refine ⟨hi.comp_snd _,?_⟩
  rw [draws,integral_fun_snd (fun y => s.risk c.t (z+c.h • y)),probReal_univ,one_smul]
  exact he

theorem improve {C : ℝ} (h : s.Good C) (x z : E d) :
    s.risk c.r z ≤ d*c.r^2 + s.score c.r x z +
      C*(d*c.t^2) + 2*c.w^2*(d*c.r^2) := by
  have := c.probability s x
  obtain ⟨i,e⟩ := c.free_risk s x z
  have g := c.score_int s x z
  have j : Integrable (fun p => d*c.t^2 + s.score c.t (c.jump x p) (z+c.h • p.2))
      (c.draws s x) := (integrable_const _).add g
  have k := integral_mono i (j.add (integrable_const (C*(d*c.t^2))))
    (fun p => h c.t c.tp (c.jump x p) (z+c.h • p.2))
  simp only [Pi.add_apply] at k
  rw [e,integral_add j (integrable_const _),integral_add (integrable_const _) g,
    integral_const,integral_const,probReal_univ,one_smul,one_smul] at k
  linarith only [k,c.comparison s x z,congrArg ((d:ℝ) * ·) c.balance]

end Split

end BabaiDiameter.LogLog.Bridge
