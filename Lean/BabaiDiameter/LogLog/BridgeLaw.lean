import BabaiDiameter.LogLog.BridgeTranslate

/-! Gaussian shifts conditioned on a fixed convex region. All moment
identities hold at each positive standard deviation. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

structure Region (d : ℕ) where
  carrier : Set (E d)
  closed : IsClosed carrier
  cv : Convex ℝ carrier
  inside : (interior carrier).Nonempty

variable {d : ℕ}

def free (r : ℝ) (x : E d) : Measure (E d) :=
  (stdGaussian (E d)).map (fun z => x + r • z)

instance (r : ℝ) (x : E d) : IsProbabilityMeasure (free r x) := by
  unfold free
  constructor
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,measure_univ]

theorem free_standard : free 1 (0:E d) = stdGaussian (E d) := by
  simp [free]

theorem free_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {f : E d → F} (hf : Measurable f) (r : ℝ) (x : E d) :
    ∫ y, f y ∂free r x = ∫ z, f (x + r • z) ∂stdGaussian (E d) :=
  integral_map (Measurable.aemeasurable (by fun_prop)) hf.aestronglyMeasurable

namespace Region
variable (s : Region d) {r : ℝ}

def law (r : ℝ) (x : E d) : Measure (E d) := ProbabilityTheory.cond (free r x) s.carrier
def mean (r : ℝ) (x : E d) := ∫ y, y ∂s.law r x

theorem measurable : MeasurableSet s.carrier := s.closed.measurableSet

theorem free_mass (r : ℝ) (x : E d) : (free r x).real s.carrier = mass s.carrier r x := by
  rw [measureReal_def,free,Measure.map_apply (by fun_prop) s.measurable]
  rfl

theorem mass_ne (hr : 0 < r) (x : E d) : free r x s.carrier ≠ 0 := by
  have h := (mass_pos s.inside hr x).ne'
  rw [← s.free_mass] at h
  exact (ENNReal.toReal_ne_zero.mp h).1

theorem probability (hr : 0 < r) (x : E d) : IsProbabilityMeasure (s.law r x) :=
  cond_isProbabilityMeasure (s.mass_ne hr x)

theorem in_region (r : ℝ) (x : E d) : ∀ᵐ y ∂s.law r x, y ∈ s.carrier := by
  rw [ae_iff,law,cond_apply s.measurable]
  change _ * free r x (s.carrier ∩ s.carrierᶜ) = 0
  simp

theorem square (hr : 0 < r) (x : E d) : MemLp (fun y => y) 2 (s.law r x) := by
  have hi : MemLp (fun y => y) 2 (free r x) := by
    unfold free
    rw [memLp_map_measure_iff (by fun_prop) (Measurable.aemeasurable (by fun_prop))]
    exact (memLp_const x).add (IsGaussian.memLp_two_id.const_smul r)
  exact (hi.restrict _).smul_measure (ENNReal.inv_ne_top.mpr (s.mass_ne hr x))

theorem int (hr : 0 < r) (x : E d) : Integrable (fun y => y) (s.law r x) := by
  have := s.probability hr x
  exact (s.square hr x).integrable (by norm_num)

theorem integral_law {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {f : E d → F} (hf : Measurable f) (r : ℝ) (x : E d) :
    ∫ y, f y ∂s.law r x = (mass s.carrier r x)⁻¹ •
      ∫ z, s.carrier.indicator f (x + r • z) ∂stdGaussian (E d) := by
  rw [law,ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,← s.free_mass,
    ← integral_indicator s.measurable,free_integral (hf.indicator s.measurable)]
  rfl

theorem kernel_shift (r : ℝ) (x v : E d) :
    mass s.carrier r (x+r^2 • v) =
      ∫ z, exp (⟪r • v,z⟫ - ‖r • v‖^2/2) * s.carrier.indicator (1 : E d → ℝ) (x+r • z)
        ∂stdGaussian (E d) := by
  let f : E d → ℝ := fun z => s.carrier.indicator 1 (x+r • z)
  have h : Measurable f := (measurable_one.indicator s.measurable).comp (by fun_prop)
  rw [← s.free_mass,← integral_indicator_one s.measurable,
    free_integral (measurable_one.indicator s.measurable)]
  refine Eq.trans ?_ (translate (r • v) h)
  congr 1
  ext y
  rw [show x + r^2 • v + r • y = x + r • (y + r • v) by module]

theorem laplace (r : ℝ) (x v z : E d) :
    ∫ y, exp ⟪v,y-z⟫ ∂s.law r x =
      (mass s.carrier r x)⁻¹ * (exp (⟪v,x-z⟫ + r^2 * ‖v‖^2/2) *
        mass s.carrier r (x+r^2 • v)) := by
  rw [s.integral_law (by fun_prop),s.kernel_shift,smul_eq_mul,← integral_const_mul (exp _)]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  by_cases h : x+r • y ∈ s.carrier
  · rw [indicator_of_mem h,indicator_of_mem h,Pi.one_apply,mul_one,← exp_add]
    congr 1
    rw [inner_sub_right,inner_add_right,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  · simp [h]

theorem int_exp (hr : 0 < r) (x v z : E d) :
    Integrable (fun y => exp ⟪v,y-z⟫) (s.law r x) := by
  by_contra h
  have p : 0 < ∫ y, exp ⟪v,y-z⟫ ∂s.law r x := by
    rw [s.laplace]
    exact mul_pos (inv_pos.mpr (mass_pos s.inside hr _))
      (mul_pos (exp_pos _) (mass_pos s.inside hr _))
  exact p.ne' (integral_undef h)

end Region

end BabaiDiameter.LogLog.Bridge
