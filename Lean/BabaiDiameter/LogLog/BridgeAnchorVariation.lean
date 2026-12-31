import BabaiDiameter.LogLog.BridgeAnchorScale

/-! A dimension-free bound on the variation of the local differential. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

theorem Scale.Window.variation_factor {s : Scale} {σ ε t : ℝ} (w : s.Window σ ε t) :
    (4*s.c/ε^2) / √t ≤ √s.J / s.power 1149 := by
  have h : 2 * (4*s.c/ε^2) ≤ s.R := by
    have m : 16*s.A^2 ≤ s.R := by
      apply (mul_le_mul_of_nonneg_right (by linarith only [s.A_big] : 16 ≤ s.A)
        (sq_nonneg _)).trans
      rw [← pow_succ']
      exact (pow_le_pow_right₀ s.A1 (by decide : 3 ≤ 20)).trans_eq s.A_R
    have b := mul_le_mul s.c2 (pow_le_pow_left₀ (inv_nonneg.mpr w.ep.le) w.inv 2)
      (sq_nonneg _) (by norm_num)
    rw [div_eq_mul_inv, ← inv_pow]
    linarith only [b,m]
  have k : σ ≤ 2*√t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt w.tp.le]
    linarith only [w.2.2.2.2.1,w.tp]
  have e := mul_le_mul_of_nonneg_right h (s.power_pos 1149).le
  rw [mul_comm s.R,s.power_R] at e
  rw [div_le_div_iff₀ (sqrt_pos.mpr w.tp) (s.power_pos _)]
  linarith only [e,w.1,mul_le_mul_of_nonneg_right k (sqrt_nonneg s.J)]

theorem norm_le_sqrt_hs2 {d : ℕ} (A : E d →L[ℝ] E d) : ‖A‖ ≤ √(hs2 A) := by
  apply A.opNorm_le_bound (sqrt_nonneg _)
  intro v
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (hs2_nonneg A), ← hs2_adjoint A, ← e.sum_sq_inner_right]
  unfold hs2
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← ContinuousLinearMap.adjoint_inner_left, ← mul_pow, EuclideanSpace.basisFun_apply]
  have h := norm_inner_le_norm (𝕜 := ℝ)
    (ContinuousLinearMap.adjoint A (EuclideanSpace.single i 1)) v
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

variable {G : Type} [Group G] [Fintype G] {d : ℕ} (s : Frame G d) {σ ε t : ℝ}

theorem variation (adm : s.Admissible σ ε t) (x y : E d) :
    let F := s.B ε t 1
    √(∑ i : Fin d, ‖(fderiv ℝ F x - fderiv ℝ F y) (EuclideanSpace.single i 1)‖^2) ≤
      (√s.N.J / s.N.R^1149)*‖x-y‖ := by
  dsimp only
  rw [s.B_body adm, ← s.N.power_eq]
  have b := (s.body 1).B_derivative_dist s.N.cp adm.1.ep adm.1.tp adm.1.e1 x y
  apply (sqrt_le_sqrt b).trans
  rw [sqrt_div (by positivity), ← mul_pow, sqrt_sq (by have := s.N.cp; positivity),
    mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right adm.1.variation_factor (norm_nonneg _)

end BabaiDiameter.LogLog.Bridge
