import BabaiDiameter.LogLog.BridgeRelative

/-! Stability of the inverse point and the local map under a
mean-square perturbation of the underlying projection. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

theorem hs2_difference (A B C : E d →L[ℝ] E d) :
    hs2 (A-C) ≤ 2 * hs2 (A-B) + 2 * hs2 (B-C) := by
  unfold hs2
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  let v : E d := EuclideanSpace.single i 1
  simp only [sub_apply]
  apply (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le_norm_sub_add_norm_sub (A v) (B v) (C v)) 2).trans
  linarith only [sq_nonneg (‖A v-B v‖-‖B v-C v‖)]

namespace Body
variable (K P : Body d) {c ε t β : ℝ} {x y : E d}

def discrepancy (c t : ℝ) (y : E d) :=
  ∫ z, ‖K.V c (y+√t • z)-P.V c (y+√t • z)‖^2 ∂stdGaussian (E d)

theorem discrepancy_int (c t : ℝ) (y : E d) :
    Integrable (fun z => ‖K.V c (y+√t • z)-P.V c (y+√t • z)‖^2) (stdGaussian (E d)) :=
  ((K.V_L2 c (affine_L2 y √t)).sub (P.V_L2 c (affine_L2 y √t))).norm.integrable_sq

theorem smooth_square : ‖K.smooth c t y-P.smooth c t y‖^2 ≤ K.discrepancy P c t y := by
  let F (z : E d) := K.V c (y+√t • z)-P.V c (y+√t • z)
  have i : MemLp F 2 (stdGaussian (E d)) :=
    (K.V_L2 c (affine_L2 y √t)).sub (P.V_L2 c (affine_L2 y √t))
  have a := norm_variance i 0
  simp only [sub_zero] at a
  unfold smooth
  rw [← integral_sub (K.V_int _ _ _) (P.V_int _ _ _)]
  apply le_trans (le_add_of_nonneg_left (show
    0 ≤ ∫ z, ‖F z-(∫ w, F w ∂stdGaussian (E d))‖^2 ∂stdGaussian (E d) from
    integral_nonneg fun _ => sq_nonneg _))
  exact a.symm.le

theorem solve_stability (hc : 0 < c) (he : 0 < ε) (hβ : 0 ≤ β)
    (bound : K.discrepancy P c t (K.solve c ε t x) ≤ β^2) :
    ε*‖K.solve c ε t x-P.solve c ε t x‖ ≤ β := by
  have a := P.strong hc ε t (K.solve c ε t x) (P.solve c ε t x)
  rw [P.solve_equation hc he,← K.solve_equation hc he t x,
    add_sub_add_right_eq_sub,norm_sub_rev (P.smooth c t _)] at a
  have b := K.smooth_square P (c:=c) (t:=t) (y:=K.solve c ε t x)
  exact a.trans (le_of_sq_le_sq (b.trans bound) hβ)

theorem B_stability (hc : 0 < c) (he : 0 < ε) (hβ : 0 ≤ β)
    (bound : K.discrepancy P c t (K.solve c ε t x) ≤ β^2) :
    ‖K.B c ε t x-P.B c ε t x‖ ≤ β := by
  have e : K.B c ε t x-P.B c ε t x = ε • (P.solve c ε t x-K.solve c ε t x) := by
    rw [eq_sub_of_add_eq (K.B_equation hc he t x),
      eq_sub_of_add_eq (P.B_equation hc he t x),smul_sub]
    abel
  rw [e,norm_smul,Real.norm_of_nonneg he.le,norm_sub_rev]
  exact K.solve_stability P hc he hβ bound

end Body

end BabaiDiameter.LogLog.Bridge
