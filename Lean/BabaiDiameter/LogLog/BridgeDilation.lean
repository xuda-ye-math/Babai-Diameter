import BabaiDiameter.LogLog.BridgeDensity

/-! Scaling a fixed region and comparing its translated Gaussian mass at
two nearby scales. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

def dilate (B : Set (E d)) (t : ℝ) : Set (E d) := {x | exp (-t) • x ∈ B}

theorem scaled_mem {B : Set (E d)} (t h : ℝ) (z : E d) :
    exp h • z ∈ dilate B (t+h) ↔ z ∈ dilate B t := by
  simp only [dilate,mem_ofPred_eq,smul_smul,← exp_add,show -(t+h)+h = -t by ring]

theorem dilate_zero (B : Set (E d)) : dilate B 0 = B := by
  ext x
  simp [dilate]

namespace Region
variable (s : Region d)

def stretch (t : ℝ) : Region d where
  carrier := dilate s.carrier t
  closed := s.closed.preimage (show Continuous (fun x => exp (-t) • x) by fun_prop)
  cv := s.cv.linear_preimage (exp (-t) • (LinearMap.id : E d →ₗ[ℝ] E d))
  inside := by
    obtain ⟨x,hx⟩ := s.inside
    have p : Continuous (fun y : E d => exp (-t) • y) := by fun_prop
    have h : {y | exp (-t) • y ∈ interior s.carrier} ⊆ interior (dilate s.carrier t) :=
      interior_maximal (fun y hy => show exp (-t) • y ∈ s.carrier from interior_subset hy)
        (isOpen_interior.preimage p)
    refine ⟨exp t • x,h ?_⟩
    simpa only [mem_ofPred_eq,exp_neg,inv_smul_smul₀ (exp_pos t).ne'] using hx

def volumeAt (t : ℝ) (u : E d) := mass (s.stretch t).carrier 1 u
def profile (t : ℝ) (u : E d) := log (s.volumeAt t u)

theorem vol_pos (t : ℝ) (u : E d) : 0 < s.volumeAt t u :=
  mass_pos (s.stretch t).inside zero_lt_one u

theorem vol_free (t : ℝ) (u : E d) :
    s.volumeAt t u = (free 1 u).real (dilate s.carrier t) := ((s.stretch t).free_mass 1 u).symm

theorem vol_origin : s.volumeAt 0 0 = (stdGaussian (E d)).real s.carrier := by
  rw [s.vol_free,dilate_zero,free_standard]

theorem profile_le (t : ℝ) (u : E d) : s.profile t u ≤ 0 := by
  exact log_nonpos (s.vol_pos t u).le (by
    rw [s.vol_free]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ)

theorem nested (h : (0:E d) ∈ s.carrier) {a b : ℝ} (hab : a ≤ b) :
    dilate s.carrier a ⊆ dilate s.carrier b := by
  intro x hx
  change exp (-a) • x ∈ s.carrier at hx
  change exp (-b) • x ∈ s.carrier
  have m := s.cv.smul_mem_of_zero_mem h hx
    (show exp (a-b) ∈ Icc 0 1 from ⟨exp_nonneg _,exp_le_one_iff.mpr (by linarith)⟩)
  rwa [smul_smul,← exp_add,show a-b + -a = -b by ring] at m

theorem profile_mono (h : (0:E d) ∈ s.carrier) (u : E d) : Monotone (fun t => s.profile t u) := by
  intro a b hab
  apply log_le_log (s.vol_pos _ _)
  rw [s.vol_free,s.vol_free]
  exact measureReal_mono (s.nested h hab)

theorem ratio (t h : ℝ) (u : E d) :
    (∫ z, exp (logRatio h u z) ∂(s.stretch t).law 1 u) =
      (s.volumeAt t u)⁻¹ * s.volumeAt (t+h) u := by
  rw [law,ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    volumeAt,volumeAt,← (s.stretch t).free_mass,← (s.stretch (t+h)).free_mass,
    ← integral_indicator_one (s.stretch (t+h)).measurable,
    dilated_density (measurable_one.indicator (s.stretch (t+h)).measurable) _ h,
    ← integral_indicator (s.stretch t).measurable]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only [stretch]
  by_cases k : z ∈ dilate s.carrier t
  · rw [indicator_of_mem k,indicator_of_mem ((scaled_mem t h z).mpr k),Pi.one_apply,mul_one]
  · rw [indicator_of_notMem k,indicator_of_notMem (mt (scaled_mem t h z).mp k),mul_zero]

theorem ratio_int (t h : ℝ) (u : E d) :
    Integrable (fun z => exp (logRatio h u z)) ((s.stretch t).law 1 u) := by
  by_contra ni
  exact (mul_pos (inv_pos.mpr (s.vol_pos t u)) (s.vol_pos (t+h) u)).ne'
    ((s.ratio t h u).symm.trans (integral_undef ni))

end Region

end BabaiDiameter.LogLog.Bridge
