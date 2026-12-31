import BabaiDiameter.LogLog.BridgeStability

/-! Perturbation bound for the differential in Hilbert–Schmidt norm. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Body
variable {d : ℕ} (K P : Body d) {c ε t β : ℝ} {x : E d}

private theorem perturb_arith {r : ℝ} (hc : 0 < c) (c2 : c ≤ 2) (he : 0 < ε)
    (e1 : ε ≤ 1) (ht : 0 < t) (hr : 0 ≤ r) (a : ε*r ≤ β) :
    2*(β^2/t) + 2*(c^2*r^2/t) ≤ (4*β/(ε*√t))^2 := by
  have m : ε^2 * r^2 ≤ β^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) a 2
  have n := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he.le e1 2) (sq_nonneg β)
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le c2 2)
    (mul_nonneg (sq_nonneg ε) (sq_nonneg r))
  rw [div_pow,mul_pow ε,sq_sqrt ht.le]
  field_simp
  linarith only [m,n,b,sq_nonneg β]

theorem R_stability (hc : 0 < c) (c2 : c ≤ 2) (he : 0 < ε) (e1 : ε ≤ 1)
    (ht : 0 < t) (hβ : 0 ≤ β) (bound : K.discrepancy P c t (K.solve c ε t x) ≤ β^2) :
    hs2 (K.R c ε t x - P.R c ε t x) ≤ (4*β/(ε*√t))^2 := by
  let y := K.solve c ε t x
  let z := P.solve c ε t x
  have m := (K.D_compare P c c ht y y).trans (div_le_div_of_nonneg_right bound ht.le)
  have n := P.D_dist hc.le ht y z
  apply (hs2_difference _ (P.D c t y) _).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left m (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left n (by norm_num : (0:ℝ) ≤ 2))).trans
  exact perturb_arith hc c2 he e1 ht (norm_nonneg _) (K.solve_stability P hc he hβ bound)

theorem total_stability (hc : 0 < c) (c2 : c ≤ 2) (he : 0 < ε) (e1 : ε ≤ 1)
    (ht : 0 < t) (hβ : 0 ≤ β) (bound : K.discrepancy P c t (K.solve c ε t x) ≤ β^2) :
    ‖K.B c ε t x-P.B c ε t x‖ +
      √(hs2 (fderiv ℝ (K.B c ε t) x - fderiv ℝ (P.B c ε t) x)) ≤
      β * (1 + 8/(ε^2*√t)) := by
  have b : (1+ε)/ε ≤ 2/ε := div_le_div_of_nonneg_right (by linarith only [e1]) he.le
  have u := (K.B_derivative_compare P hc he ht x x).trans
    (mul_le_mul (pow_le_pow_left₀ (by positivity) b 2) (K.R_stability P hc c2 he e1 ht hβ bound)
      (hs2_nonneg _) (sq_nonneg _))
  rw [← mul_pow] at u
  have v := (sqrt_le_iff.mpr ⟨by positivity,u⟩)
  exact (add_le_add (K.B_stability P hc he hβ bound) v).trans_eq (by ring)

end Body

end BabaiDiameter.LogLog.Bridge
