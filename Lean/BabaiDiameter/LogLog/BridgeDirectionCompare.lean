import BabaiDiameter.LogLog.BridgeDirectionBudget

/-! Pass from an inverse derivative difference to a single random direction in the projection derivative. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Body
variable {d : ℕ} (K : Body d) {c ε t : ℝ}

theorem scaled_A (hc : 0 < c) (he : 0 < ε) (he' : ε ≤ 1)
    (ht : 0 < t) (x z : E d) : ‖((1+ε)*ε) • (K.A c ε t x z)‖ ≤ 2*‖z‖ := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (1+ε)*ε)]
  calc
    _ ≤ (1+ε)*ε * (ε⁻¹ * ‖z‖) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact ((K.A c ε t x).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right (K.A_norm hc he ht x) (norm_nonneg _))
    _ = (1+ε)*‖z‖ := by rw [mul_assoc,←mul_assoc ε,mul_inv_cancel₀ he.ne',one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [he']) (norm_nonneg _)

theorem B_direction (hc : 0 < c) (he : 0 < ε) (he' : ε ≤ 1)
    (ht : 0 < t) (x w v : E d) :
    ‖(fderiv ℝ (K.B c ε t) x - fderiv ℝ (K.B c ε t) w) v‖^2 ≤
    4*‖(K.R c ε t x-K.R c ε t w) (K.A c ε t w v)‖^2 := by
  rw [K.B_derivative_difference K hc he ht, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact (pow_le_pow_left₀ (norm_nonneg _) (K.scaled_A hc he he' ht x _) 2).trans_eq
    (by rw [mul_pow]; norm_num)

end Body

namespace Frame
variable {G : Type} [Group G] [Fintype G] {d : ℕ} (s : Frame G d) {σ ε t : ℝ}

theorem substitute_direction (adm : s.Admissible σ ε t) (A : E d →L[ℝ] E d)
    (op : ‖A‖ ≤ s.N.R^(0.001:ℝ)) {ι : Type} [Fintype ι] (μ : Law ι) (b : ι → E d)
    (proxy : Proxy μ b (s.N.R^45/s.N.J)) :
    Proxy μ (fun i => s.K.A s.N.c ε t s.w (A (b i))) (s.N.power 49/s.N.J) := by
  let P := (s.K.A s.N.c ε t s.w).comp A
  have h : ‖P‖ ≤ s.N.power 2 := by
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    have a := (s.K.A_norm s.N.cp adm.1.ep adm.1.tp s.w).trans
      (adm.1.inv.trans s.N.A_le)
    exact (mul_le_mul a (op.trans (Strip.lip_one s.N)) (norm_nonneg _) s.N.Rp.le).trans_eq
      (by rw [←sq,s.N.power_eq])
  have g := proxy.linear (div_nonneg (pow_nonneg s.N.Rp.le _) s.N.Jp.le) P h
  rw [← s.N.power_eq 45,s.N.power_sq,← mul_div_assoc,s.N.power_mul] at g
  exact g

end Frame

end BabaiDiameter.LogLog.Bridge
