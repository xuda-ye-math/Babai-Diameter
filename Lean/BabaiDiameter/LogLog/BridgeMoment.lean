import BabaiDiameter.LogLog.BridgeTower

/-! Conditional second moments and their uniform control under a random shift. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem int_inner {f g : α → E d} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun a => ⟪f a,g a⟫) μ := by
  apply (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner (𝕜:=ℝ) hg.aestronglyMeasurable)
  refine ae_of_all _ fun a => ?_
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm _ _

theorem norm_variance [IsProbabilityMeasure μ] {f : α → E d}
    (hf : MemLp f 2 μ) (z : E d) :
    let m := ∫ u, f u ∂μ
    (∫ u, ‖f u-z‖^2 ∂μ) = (∫ u, ‖f u-m‖^2 ∂μ) + ‖m-z‖^2 := by
  intro m
  have h : Integrable (fun u => f u-m) μ := (hf.integrable (by norm_num)).sub (integrable_const _)
  have g : Integrable (fun u => ‖f u-m‖^2) μ := (hf.sub (memLp_const m)).norm.integrable_sq
  have eq (u : α) : ‖f u-z‖^2 = ‖f u-m‖^2 + 2 * ⟪m-z,f u-m⟫ + ‖m-z‖^2 := by
    rw [show f u-z = (f u-m)+(m-z) by abel,norm_add_sq_real,real_inner_comm (m-z) (f u-m)]
  have c := (h.const_inner (𝕜:=ℝ) (m-z)).const_mul 2
  simp_rw [eq]
  have gc : Integrable (fun u => ‖f u-m‖^2 + 2 * ⟪m-z,f u-m⟫) μ := g.add c
  rw [integral_add gc (integrable_const _),integral_add g c,
    integral_const_mul,integral_inner h,integral_sub (hf.integrable (by norm_num)) (integrable_const _)]
  simp [m]

namespace Region

variable (s : Region d) {r : ℝ}

def moment (r : ℝ) (z x : E d) : ℝ := ∫ y, ‖y-z‖^2 ∂s.law r x

def spread (r : ℝ) (x : E d) : ℝ := s.moment r (s.mean r x) x

theorem centered (hr : 0 < r) (z x : E d) :
    s.moment r z x = s.spread r x + ‖s.mean r x-z‖^2 := by
  have := s.probability hr x
  exact norm_variance (s.square hr x) z

theorem minimize (hr : 0 < r) (z x : E d) : s.spread r x ≤ s.moment r z x := by
  rw [s.centered hr]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem shift_L2 [IsFiniteMeasure μ] {f : α → E d} (hf : MemLp f 2 μ) (hr : 0 < r) :
    MemLp (fun a => s.mean r (f a)) 2 μ := by
  have m : AEStronglyMeasurable (fun a => s.mean r (f a)) μ :=
    (s.lipschitz hr).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have h : MemLp (fun a => s.mean r (f a)-s.mean r 0) 2 μ := by
    apply hf.mono (m.sub (aestronglyMeasurable_const))
    exact ae_of_all _ fun a => by simpa only [Pi.sub_apply,sub_zero] using s.contraction hr (f a) 0
  simpa only [Pi.add_def,sub_add_cancel] using h.add (memLp_const (s.mean r 0))

theorem mass_measurable (r : ℝ) : Measurable (mass s.carrier r) := by
  have e : mass s.carrier r =
      fun x => ∫ y, s.carrier.indicator (1:E d → ℝ) (x+r • y) ∂stdGaussian (E d) := by
    ext x
    rw [← s.free_mass,← integral_indicator_one s.measurable,
      free_integral (measurable_one.indicator s.measurable)]
  rw [e]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact ((measurable_one.indicator s.measurable).comp
    (show Measurable (fun p : E d × E d => p.1+r • p.2) by fun_prop)).stronglyMeasurable

theorem moment_measurable (r : ℝ) (z : E d) : Measurable (s.moment r z) := by
  have f : Measurable (fun y => ‖y-z‖^2) := by fun_prop
  unfold moment
  simp_rw [s.integral_law f,smul_eq_mul]
  apply (s.mass_measurable r).inv.mul
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact ((f.indicator s.measurable).comp
    (show Measurable (fun p : E d × E d => p.1+r • p.2) by fun_prop)).stronglyMeasurable

theorem moment_int [IsFiniteMeasure μ] {f : α → E d} (hf : MemLp f 2 μ) (hr : 0 < r)
    (z : E d) : Integrable (fun a => s.moment r z (f a)) μ := by
  have l2 := s.shift_L2 hf hr
  have g : Integrable (fun a => ‖s.mean r (f a)-z‖^2) μ :=
    (l2.sub (memLp_const z)).norm.integrable_sq
  apply ((integrable_const (d*r^2)).add g).mono'
    ((s.moment_measurable _ _).comp_aemeasurable hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  refine ae_of_all _ fun a => ?_
  have nn : 0 ≤ s.moment r z (f a) := integral_nonneg fun _ => sq_nonneg _
  rw [Function.comp_apply,Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg nn,s.centered hr]
  exact add_le_add_left (s.trace_bound hr _) _

theorem spread_int [IsFiniteMeasure μ] {f : α → E d} (hf : MemLp f 2 μ) (hr : 0 < r) :
    Integrable (fun a => s.spread r (f a)) μ := by
  have e : (fun a => s.spread r (f a)) =
      fun a => s.moment r 0 (f a) - ‖s.mean r (f a)‖^2 := by
    ext a
    rw [s.centered hr,sub_zero,add_sub_cancel_right]
  rw [e]
  exact (s.moment_int hf hr 0).sub (s.shift_L2 hf hr).norm.integrable_sq

end Region

end BabaiDiameter.LogLog.Bridge
