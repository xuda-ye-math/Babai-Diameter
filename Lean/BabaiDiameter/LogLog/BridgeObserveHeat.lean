import BabaiDiameter.LogLog.BridgeProxy

/-! Splitting the smoothing variance into two independent equal parts. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Observation

variable {d : ℕ} (K : Body d) {c t : ℝ}

theorem D_continuous (cp : 0 < c) (tp : 0 < t) : Continuous (K.D c t) := by
  have h : LipschitzWith ⟨c/√t,by positivity⟩ (K.D c t) := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    apply (norm_le_sqrt_hs2 _).trans
    apply (sqrt_le_sqrt (K.D_dist cp.le tp x y)).trans_eq
    rw [sqrt_div (by positivity),← mul_pow,sqrt_sq (by positivity),mul_div_right_comm]
    rfl
  exact h.continuous

theorem gaussian_pair (tp : 0 < t) (x : E d) :
    (∫ z, K.smooth c (t/2) (x+√(t/2) • z) ∂stdGaussian (E d)) = K.smooth c t x := by
  let r := √(1/2:ℝ)
  let f (p : E d × E d) := r • p.1 + r • p.2
  have unit : r^2 + r^2 = 1 := by
    unfold r
    rw [sq_sqrt (by norm_num)]
    norm_num
  have law : MeasurePreserving f (standardPair d) (stdGaussian (E d)) :=
    measurePreserving_fst.comp (preserve_rotation unit)
  have scale : √t*r = √(t/2) := by rw [show t/2 = t*(1/2) by ring, sqrt_mul tp.le]
  let g (p : E d × E d) := K.V c (x + √t • f p)
  have i : Integrable g (standardPair d) :=
    (integrable_const K.radius).mono' ((K.V_sample c t x).aestronglyMeasurable.comp_measurable
      law.measurable) (ae_of_all _ fun _ => K.V_le _ _)
  have eq : K.smooth c t x = ∫ p, g p ∂standardPair d := by
    unfold Body.smooth
    rw [← law.map_eq,integral_map law.measurable.aemeasurable
      (K.V_sample c t x).aestronglyMeasurable]
  rw [eq,integral_prod g i]
  simp only [Body.smooth,g,f,smul_add,smul_smul,scale,add_assoc]

theorem D_semigroup (cp : 0 < c) (tp : 0 < t) (x : E d) :
    (∫ z, K.D c (t/2) (x+√(t/2) • z) ∂stdGaussian (E d)) = K.D c t x := by
  let F (u z : E d) := K.smooth c (t/2) (u+√(t/2) • z)
  let H (u z : E d) := K.D c (t/2) (u+√(t/2) • z)
  have cont (u : E d) : Continuous (F u) :=
    (show Continuous (K.smooth c (t/2)) from continuous_iff_continuousAt.mpr
      fun _ => (K.hasFDerivAt_smooth c (half_pos tp) _).continuousAt).comp (by fun_prop)
  have i : Integrable (F x) (stdGaussian (E d)) :=
    (integrable_const K.radius).mono' (cont x).aestronglyMeasurable
      (ae_of_all _ fun _ => K.norm_le_radius (K.smooth_mem _ _ _))
  have mh : Continuous (H x) := (D_continuous K cp (half_pos tp)).comp (by fun_prop)
  have der (z u : E d) : HasFDerivAt (fun v => F v z) (H u z) u := by
    have a := (K.hasFDerivAt_smooth c (half_pos tp) (u+√(t/2) • z)).comp u
      ((hasFDerivAt_id u).add_const (√(t/2) • z))
    rw [ContinuousLinearMap.comp_id] at a
    exact a
  have k := hasFDerivAt_integral_of_dominated_of_fderiv_le (F:=F) (F':=H) (bound:=fun _ => c)
    (univ_mem : univ ∈ 𝓝 x) (Eventually.of_forall fun u => (cont u).aestronglyMeasurable)
    i mh.aestronglyMeasurable (ae_of_all _ fun _ _ _ => K.D_norm cp.le _ _)
    (integrable_const c) (ae_of_all _ fun z v _ => der z v)
  rw [show (fun u => ∫ z, F u z ∂stdGaussian (E d)) = K.smooth c t from
    funext (gaussian_pair K tp)] at k
  exact k.unique (K.hasFDerivAt_smooth c tp x)

end Observation

end BabaiDiameter.LogLog.Bridge
