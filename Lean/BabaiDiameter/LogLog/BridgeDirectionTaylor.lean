import BabaiDiameter.LogLog.BridgeDirectionMean

/-! Taylor bounds along a deterministic segment or a finite family of random segments. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Perturbation
variable {d : ℕ} {F : E d → E d}

theorem ordinary_bound (hF : ∀ x, HasFDerivAt F (fderiv ℝ F x) x)
    (w h : E d) {K : ℝ} (kp : 0 ≤ K)
    (var : ∀ x, ‖fderiv ℝ F x-fderiv ℝ F w‖ ≤ K*‖x-w‖) :
    ‖F (w+h) - F w - fderiv ℝ F w h‖ ≤ ‖h‖^2 * K := by
  let D := fderiv ℝ F w
  let g : E d → E d := F - D
  let C := Metric.closedBall w ‖h‖
  have f (x : E d) : HasFDerivAt g (fderiv ℝ F x - D) x := (hF x).sub D.hasFDerivAt
  have b (x : E d) (hx : x ∈ C) : ‖fderiv ℝ F x-D‖ ≤ K * ‖h‖ := by
    rw [Metric.mem_closedBall,dist_eq_norm] at hx
    exact (var x).trans (mul_le_mul_of_nonneg_left hx kp)
  have u : w+h ∈ C := by rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left]
  have a := (convex_closedBall w ‖h‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (f x).hasFDerivWithinAt) b (Metric.mem_closedBall_self (norm_nonneg h)) u
  have eq : g (w+h)-g w = F (w+h)-F w-D h := by
    simp only [g,Pi.sub_apply,map_add]
    abel
  rw [eq,add_sub_cancel_left,mul_assoc,← sq,mul_comm K] at a
  exact a

theorem segment (hF : ∀ x, HasFDerivAt F (fderiv ℝ F x) x) (w a : E d)
    (r : ℝ) (v : E d) (u : ℝ) :
    HasDerivAt
      (fun t => F (a+(t*r) • v) - F a - (t*r) • (fderiv ℝ F w v))
      (r • ((fderiv ℝ F (a+(u*r) • v)-fderiv ℝ F w) v)) u := by
  have e : HasDerivAt (fun t : ℝ => t*r) r u := by
    simpa only [one_mul] using (hasDerivAt_id' u).mul_const r
  have k := (hF (a+(u*r) • v)).comp_hasDerivAt u ((e.smul_const v).const_add a)
  simpa only [Function.comp_def,map_smul,sub_apply,smul_sub] using
    (k.sub_const (F a)).fun_sub (e.smul_const (fderiv ℝ F w v))

theorem random_bound (hF : ∀ x, HasFDerivAt F (fderiv ℝ F x) x) (w a : E d)
    (r : ℝ) {ι : Type} [Fintype ι] (μ : Law ι) (v : ι → E d) {K : ℝ}
    (var : ∀ u ∈ Icc (0:ℝ) 1, μ.ex (fun i =>
      ‖(fderiv ℝ F (a+(u*r) • v i)-fderiv ℝ F w) (v i)‖^2) ≤ K) :
    μ.ex (fun i => ‖F (a+r • v i)-F a-r • fderiv ℝ F w (v i)‖^2) ≤ r^2*K := by
  let f := fun i (u : ℝ) => F (a+(u*r) • v i) - F a - (u*r) • (fderiv ℝ F w (v i))
  let g := fun i (u : ℝ) => r • ((fderiv ℝ F (a+(u*r) • v i)-fderiv ℝ F w) (v i))
  have b (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : μ.ex (fun i => ‖g i u‖^2) ≤ r^2*K := by
    simp only [g,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Law.ex_const_mul]
    exact mul_le_mul_of_nonneg_left (var u hu) (sq_nonneg _)
  simpa only [f,one_mul] using mean_value μ f g (by intro i; simp [f])
    (fun i => segment hF w a r (v i)) b

end Perturbation

end BabaiDiameter.LogLog.Bridge
