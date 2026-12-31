import BabaiDiameter.LogLog.BridgePotential

/-! Heat averages of the projection and regularized support function.
The same quadratic estimate controls shifts of both center and scale. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

theorem affine_L2 (x : E d) (r : ℝ) :
    MemLp (fun z => x+r • z) 2 (stdGaussian (E d)) :=
  (memLp_const x).add (IsGaussian.memLp_two_id.const_smul r)

namespace Body
variable (K : Body d) {c : ℝ}

def smooth (c t : ℝ) (x : E d) :=
  ∫ z, K.V c (x + √t • z) ∂stdGaussian (E d)

def energy (c t : ℝ) (x : E d) :=
  ∫ z, K.phi c (x + √t • z) ∂stdGaussian (E d)

def D (c t : ℝ) (x : E d) := fderiv ℝ (K.smooth c t) x

section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {f g : α → E d}

theorem V_L2 (c : ℝ) (hf : MemLp f 2 μ) : MemLp (fun z => K.V c (f z)) 2 μ :=
  MemLp.of_bound ((K.V_continuous c).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    K.radius (ae_of_all _ fun _ => K.V_le _ _)

theorem phi_int (c : ℝ) (hf : MemLp f 2 μ) : Integrable (fun z => K.phi c (f z)) μ :=
  (int_inner hf (K.V_L2 c hf)).sub ((K.V_L2 c hf).norm.integrable_sq.div_const (2*c))

theorem average_remainder (hc : 0 < c) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖(∫ z, K.phi c (f z+g z) ∂μ) - (∫ z, K.phi c (f z) ∂μ) -
      (∫ z, ⟪K.V c (f z),g z⟫ ∂μ)‖ ≤ c * (∫ z, ‖g z‖^2 ∂μ) := by
  have i : Integrable (fun z => K.phi c (f z+g z)) μ := K.phi_int c (hf.add hg)
  have j := K.phi_int c hf
  rw [← integral_sub i j,← integral_sub (i.sub' j) (int_inner (K.V_L2 c hf) hg),
    ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hg.norm.integrable_sq.const_mul c)
    (ae_of_all _ fun z => K.phi_remainder hc _ _)

end

theorem V_int (c r : ℝ) (x : E d) :
    Integrable (fun z => K.V c (x+r • z)) (stdGaussian (E d)) :=
  (K.V_L2 c (affine_L2 x r)).integrable (by norm_num)

theorem smooth_mem (c t : ℝ) (x : E d) : K.smooth c t x ∈ K.carrier :=
  K.convex.integral_mem K.compact.isClosed (ae_of_all _ fun _ => K.V_mem c _) (K.V_int c _ _)

theorem smooth_dist (hc : 0 ≤ c) (t : ℝ) (x y : E d) :
    ‖K.smooth c t x-K.smooth c t y‖ ≤ c * ‖x-y‖ := by
  unfold smooth
  rw [← integral_sub (K.V_int _ _ _) (K.V_int _ _ _)]
  have a : ∀ z : E d, ‖K.V c (x+√t • z)-K.V c (y+√t • z)‖ ≤ c * ‖x-y‖ := by
    intro z
    exact (K.V_dist hc _ _).trans_eq (by rw [add_sub_add_right_eq_sub])
  simpa only [probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (ae_of_all (stdGaussian (E d)) a)

theorem energy_remainder (hc : 0 < c) (t : ℝ) (x v : E d) :
    ‖K.energy c t (x+v)-K.energy c t x-⟪K.smooth c t x,v⟫‖ ≤ c * ‖v‖^2 := by
  have a := K.average_remainder hc (affine_L2 x √t) (memLp_const v)
  simp only [real_inner_comm v,integral_inner (K.V_int _ _ _),integral_const,
    probReal_univ,one_smul,add_right_comm x _ v] at a
  rw [real_inner_comm v]
  exact a

theorem energy_gradient (hc : 0 < c) (t : ℝ) (x : E d) :
    HasGradientAt (K.energy c t) (K.smooth c t x) x := by
  rw [hasGradientAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleO_nhds_zero]
  exact quadratic_remainder c (K.energy_remainder hc t x)

theorem derivative_scale (hc : 0 < c) (x : E d) (r : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ z, K.phi c (x+s • z) ∂stdGaussian (E d))
      (∫ z, ⟪K.V c (x+r • z),z⟫ ∂stdGaussian (E d)) r := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  apply quadratic_remainder (c*d)
  intro h
  have hg : MemLp (fun z : E d => h • z) 2 (stdGaussian (E d)) :=
    IsGaussian.memLp_two_id.const_smul h
  have a := K.average_remainder hc (affine_L2 x r) hg
  simp only [add_assoc,← add_smul,real_inner_smul_right,integral_const_mul,norm_smul,
    mul_pow,gaussian_norm] at a
  simp only [smul_eq_mul]
  exact a.trans_eq (by ring)

theorem derivative_time (hc : 0 < c) {t : ℝ} (ht : 0 < t) (x : E d) :
    HasDerivAt (fun s => K.energy c s x)
      ((∫ z, ⟪K.V c (x+√t • z),z⟫ ∂stdGaussian (E d)) * (1/(2*√t))) t :=
  (K.derivative_scale hc x √t).comp t ((hasDerivAt_id' t).sqrt ht.ne')

end Body

end BabaiDiameter.LogLog.Bridge
