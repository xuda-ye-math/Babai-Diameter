import BabaiDiameter.LogLog.BridgeStripBounds

/-! A trace estimate for truncation, obtained from the first positive factor. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Strip
open ContinuousLinearMap

variable {d : ℕ} {A C : E d →L[ℝ] E d}

variable {N : Scale} {L : List (ℝ × (E d →L[ℝ] E d))}

theorem residual_trace (q : Diag A) (nn : ∀ i, 0 ≤ q.val i) {K r : ℝ}
    (h : ‖C‖ ≤ K) (point : ∀ x, ‖C x‖ ≤ r * ‖A x‖) :
    hs2 C ≤ K * r * LinearMap.trace ℝ (E d) A.toLinearMap := by
  rw [hs2_sum C q.b,q.trace,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have a := C.le_opNorm (q.b i)
  rw [q.b.orthonormal.1 i,mul_one] at a
  have b := point (q.b i)
  rw [q.eig,norm_smul,Real.norm_of_nonneg (nn _),q.b.orthonormal.1 i,mul_one] at b
  rw [sq,mul_assoc]
  exact mul_le_mul (a.trans h) b (norm_nonneg _) ((norm_nonneg _).trans (a.trans h))

theorem factor_trace {ε : ℝ} (good : GoodDerivative N ε A)
    (lo : (N.R^(0.01:ℝ))⁻¹ ≤ ε) :
    LinearMap.trace ℝ (E d) A.toLinearMap ≤ N.R^(0.01:ℝ) * N.J := by
  have rp := rpow_pos_of_pos N.Rp (0.01:ℝ)
  have e : ε⁻¹ ≤ N.R^(0.01:ℝ) :=
    ((inv_le_inv₀ good.1 (inv_pos.mpr rp)).mpr lo).trans_eq (inv_inv _)
  have h := good.trace
  rw [← le_inv_mul_iff₀ good.1] at h
  exact h.trans (mul_le_mul_of_nonneg_right e N.Jp.le)

theorem residual_hs (good : ∀ p ∈ L, GoodDerivative N p.1 p.2)
    (lo : ∀ p ∈ L, (N.R^(0.01:ℝ))⁻¹ ≤ p.1)
    (budget : log N.R ≤ (L.map Prod.fst).sum)
    (lip : ∀ u v, u ++ v = L → ‖forward v‖ ≤ N.R^(0.001:ℝ))
    (q : Diag (gram (forward L))) {θ : ℝ} (tp : 0 ≤ θ) :
    hs2 (forward L - (q.P θ).comp (forward L)) ≤
      √θ * N.R^(0.001:ℝ) * (N.R^(0.01:ℝ)*N.J) := by
  cases L with
  | nil =>
    simp only [List.map_nil,List.sum_nil] at budget
    exact (N.log_pos.not_ge budget).elim
  | cons z L =>
    rcases z with ⟨ε,A⟩
    have g : GoodDerivative N ε A := good (ε,A) (List.mem_cons_self ..)
    obtain ⟨a,nn⟩ := good_diag g
    have l : (N.R^(0.01:ℝ))⁻¹ ≤ ε := lo (ε,A) (List.mem_cons_self ..)
    have b := lip [(ε,A)] L rfl
    apply le_trans _ (mul_le_mul_of_nonneg_left (factor_trace g l)
      (mul_nonneg (sqrt_nonneg _) (rpow_nonneg N.Rp.le _)))
    apply residual_trace a nn (q.residual_norm θ tp)
    intro x
    rw [sub_apply,comp_apply]
    apply (q.residual_contract θ _).trans
    change ‖forward L (A x)‖ ≤ _
    exact ((forward L).le_opNorm _).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))

end Strip

end BabaiDiameter.LogLog.Bridge
