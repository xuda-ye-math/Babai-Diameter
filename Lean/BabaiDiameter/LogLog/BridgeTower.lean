import BabaiDiameter.LogLog.BridgeSplit

/-! Endpoint conditional expectation under a split of the increment.
The proof uses Fubini after an exact orthogonal transformation. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Split

variable {d : ℕ} (c : Split) (s : Region d) (x : E d)

abbrev draws := (s.law c.r x).prod (stdGaussian (E d))

theorem probability : IsProbabilityMeasure (c.draws s x) := by
  have := s.probability c.rp x
  unfold draws
  infer_instance

private def selected (F : E d × E d → ℝ) (p : E d × E d) : ℝ :=
  (s.carrier ×ˢ (univ:Set (E d))).indicator F (c.walk x p)

private theorem unpack {F : E d × E d → ℝ} (hm : Measurable F)
    (hi : Integrable F (c.draws s x)) :
    (∫ p, F p ∂c.draws s x) = (mass s.carrier c.r x)⁻¹ *
      ∫ u, (∫ v, c.selected s x F (u,v) ∂stdGaussian (E d)) ∂stdGaussian (E d) := by
  let B := s.carrier ×ˢ (univ : Set (E d))
  have mb : MeasurableSet B := s.measurable.prod MeasurableSet.univ
  let p := c.walk_preserving x
  unfold draws Region.law ProbabilityTheory.cond at hi ⊢
  rw [Measure.prod_smul_left,Measure.restrict_prod_eq_prod_univ] at hi ⊢
  have hj : Integrable (B.indicator F) ((free c.r x).prod (stdGaussian (E d))) := by
    rw [integrable_indicator_iff mb]
    exact (integrable_smul_measure (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
      (ENNReal.inv_ne_top.mpr (s.mass_ne c.rp _))).mp hi
  have hk : Integrable (c.selected s x F) (standardPair d) :=
    (p.integrable_comp (hm.indicator mb).aestronglyMeasurable).mpr hj
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    ← integral_indicator mb,← p.map_eq,
    integral_map p.measurable.aemeasurable (hm.indicator mb).aestronglyMeasurable,
    ← s.free_mass]
  exact congrArg (((free c.r x).real s.carrier)⁻¹ * ·) (integral_prod (c.selected s x F) hk)

private theorem first {f : E d → ℝ} (u v : E d) :
    c.selected s x (fun p => f p.1) (u,v) =
      s.carrier.indicator f (x + c.h • u + c.t • v) := by
  by_cases h : x + c.h • u + c.t • v ∈ s.carrier <;>
    simp [selected,walk,h]

private theorem bridge {g : E d → ℝ} (u v : E d) :
    c.selected s x (fun p => g (c.jump x p)) (u,v) =
      s.carrier.indicator 1 (x + c.h • u + c.t • v) * g (x+c.h • u) := by
  have mem : c.walk x (u,v) ∈ s.carrier ×ˢ (univ:Set (E d)) ↔
      x + c.h • u + c.t • v ∈ s.carrier := by simp [walk]
  unfold selected
  by_cases h : x + c.h • u + c.t • v ∈ s.carrier
  · rw [indicator_of_mem (mem.mpr h),indicator_of_mem h,Pi.one_apply,one_mul,c.take_first]
  · rw [indicator_of_notMem (mt mem.mp h),indicator_of_notMem h,zero_mul]

theorem tower {f g : E d → ℝ} (mf : Measurable f) (mg : Measurable g)
    (fi : Integrable f (s.law c.r x))
    (gi : Integrable (fun p => g (c.jump x p)) (c.draws s x))
    (test : ∀ a, g a = ∫ y, f y ∂s.law c.t a) :
    (∫ p, g (c.jump x p) ∂c.draws s x) = ∫ y, f y ∂s.law c.r x := by
  have := s.probability c.rp x
  have h := c.unpack s x (F:=fun p => f p.1) (mf.comp measurable_fst) (fi.comp_fst _)
  rw [draws,integral_fun_fst,probReal_univ,one_smul] at h
  rw [h,c.unpack s x (F:=fun p => g (c.jump x p)) (mg.comp (c.continuous_jump x).measurable) gi]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  dsimp only
  simp_rw [c.bridge s x,c.first s x]
  rw [integral_mul_const,test,s.integral_law mf,smul_eq_mul,
    ← free_integral (measurable_one.indicator s.measurable) c.t,
    integral_indicator_one s.measurable,s.free_mass,mul_inv_cancel_left₀ (mass_pos s.inside c.tp _).ne']

end Split

end BabaiDiameter.LogLog.Bridge
