import BabaiDiameter.LogLog.BridgeTiltLaw

/-! Proxy and scale comparisons for a family of orbit increments. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

theorem Proxy.mono {d : ℕ} {ι : Type} {μ : Law ι} {b : ι → E d} {q q' : ℝ}
    (h : Proxy μ b q) (le : q ≤ q') : Proxy μ b q' := by
  intro v
  exact (h v).trans (exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right le (sq_nonneg _)) (by norm_num)))

namespace Scale
variable (N : Scale)

theorem expansion_proxy {f : ℝ} (large : N.J ≤ f) :
    N.R^4/f/2 ≤ N.R^45/N.J := by
  have fp := N.Jp.trans_le large
  apply (half_le_self (div_nonneg (pow_nonneg N.Rp.le _) fp.le)).trans
  exact div_le_div₀ (pow_nonneg N.Rp.le _) (pow_le_pow_right₀ N.R1 (by decide : 4 ≤ 45))
    N.Jp large

theorem expansion_anchor : exp (-N.J*N.R/200) ≤ 1/N.R^95 := by
  apply (le_log_iff_exp_le (one_div_pos.mpr (pow_pos N.Rp _))).mp
  rw [one_div,log_inv,log_pow]
  norm_num
  linarith only [N.log_scale,N.log_pos,mul_le_mul_of_nonneg_right N.J_half N.Rp.le]

theorem expansion_double {r : ℝ} (rp : 0 < r) :
    r/N.R^95 + r/N.R^95 ≤ r/N.R^94 := by
  rw [← add_div,div_le_div_iff₀ (pow_pos N.Rp _) (pow_pos N.Rp _),
    show N.R^95 = N.R^94*N.R from pow_succ _ 94,← mul_assoc,add_mul]
  exact (show r*N.R^94+r*N.R^94 = r*N.R^94*2 by ring).trans_le
    (mul_le_mul_of_nonneg_left (by linarith only [N.R_large])
      (mul_nonneg rp.le (pow_nonneg N.Rp.le _)))

end Scale

namespace Expansion
variable {d : ℕ} {ι : Type}

theorem normalized {r : ℝ} (rp : 0 < r) {x : E d} (h : ‖x‖ ≤ r) :
    ‖r⁻¹ • x‖ ≤ 1 := by
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr rp.le)]
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr rp.le)).trans_eq (inv_mul_cancel₀ rp.ne')

theorem mean_norm [Fintype ι] (μ : Law ι) {a : ι → E d} (bd : ∀ i, ‖a i‖ ≤ 1) :
    ‖∑ i, μ.mass i • a i‖ ≤ 1 := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ μ.sum_mass.le
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul, Real.norm_of_nonneg (μ.mass_nonneg i)]
  exact mul_le_of_le_one_right (μ.mass_nonneg _) (bd _)

theorem recenter {r : ℝ} (rp : 0 < r) (x m : E d) :
    x = r • m + r • (r⁻¹ • x - m) := by
  rw [smul_sub,smul_inv_smul₀ rp.ne',add_sub_cancel]

end Expansion

end BabaiDiameter.LogLog.Bridge
