import BabaiDiameter.LogLog.BridgeDerivative
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The smoothed projection is monotone. Its differential is the
symmetric positive Hessian of the averaged support function. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Body

variable {d : ℕ} (K : Body d) {c t : ℝ}

theorem V_mono (hc : 0 < c) (x y : E d) :
    0 ≤ ⟪x-y,K.V c x-K.V c y⟫ := by
  have b := (sq_nonneg _).trans (K.proj_firm (c • x) (c • y))
  rw [← smul_sub,real_inner_smul_left] at b
  exact nonneg_of_mul_nonneg_right b hc

theorem smooth_mono (hc : 0 < c) (t : ℝ) (x y : E d) :
    0 ≤ ⟪x-y,K.smooth c t x-K.smooth c t y⟫ := by
  have ix := K.V_int c √t x
  have iy := K.V_int c √t y
  unfold smooth
  rw [← integral_sub ix iy,← integral_inner (ix.sub' iy)]
  apply integral_nonneg
  intro z
  simpa only [Pi.zero_apply,add_sub_add_right_eq_sub] using K.V_mono hc (x+√t • z) (y+√t • z)

theorem D_nonneg (hc : 0 < c) (ht : 0 < t) (x v : E d) :
    0 ≤ ⟪K.D c t x v,v⟫ := by
  have a : HasDerivAt (fun h : ℝ => x+h • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have b : HasDerivAt (fun h : ℝ => K.smooth c t (x+h • v)) (K.D c t x v) 0 := by
    simpa only [Function.comp_def,zero_smul,add_zero] using
      (K.hasFDerivAt_smooth c ht _).comp_hasDerivAt 0 a
  have e : HasDerivAt (fun h : ℝ => ⟪v,K.smooth c t (x+h • v)⟫) ⟪K.D c t x v,v⟫ 0 := by
    simpa only [inner_zero_left,add_zero,real_inner_comm (K.D c t x v) v] using
      (hasDerivAt_const (0:ℝ) v).inner ℝ b
  apply e.nonneg_of_monotone
  intro r s hrs
  obtain rfl|hl := hrs.eq_or_lt
  · exact le_rfl
  have m := K.smooth_mono hc t (x+s • v) (x+r • v)
  rw [add_sub_add_left_eq_sub,← sub_smul,real_inner_smul_left,inner_sub_right] at m
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right m (sub_pos.mpr hl))

theorem D_symmetric (hc : 0 < c) (ht : 0 < t) (x : E d) :
    (K.D c t x).toLinearMap.IsSymmetric := by
  let L : E d →L[ℝ] E d →L[ℝ] ℝ := innerSL ℝ
  have grad : ∀ y, HasFDerivAt (K.energy c t) (L (K.smooth c t y)) y :=
    fun y => (K.energy_gradient hc t y).hasFDerivAt
  have b := L.hasFDerivAt.comp x (K.hasFDerivAt_smooth c ht x)
  intro v w
  change ⟪K.D c t x v,w⟫ = ⟪v,K.D c t x w⟫
  rw [real_inner_comm (K.D c t x w) v]
  exact second_derivative_symmetric grad b v w

theorem D_positive (hc : 0 < c) (ht : 0 < t) (x : E d) :
    (K.D c t x).IsPositive :=
  ContinuousLinearMap.isPositive_def.mpr ⟨K.D_symmetric hc ht x,K.D_nonneg hc ht x⟩

end Body

end BabaiDiameter.LogLog.Bridge
