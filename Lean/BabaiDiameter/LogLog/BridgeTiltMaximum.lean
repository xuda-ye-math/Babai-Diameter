import BabaiDiameter.LogLog.BridgeTiltMean

/-! Localization and attainment of the finite Gaussian mixture maximum. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Tilting
variable {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
  (a : κ → ι → E d) {K τ : ℝ}

def sqDist (m : κ → E d) (i : ι) : ℝ := ∑ j, ‖a j i-m j‖^2

def weight (τ : ℝ) (m : κ → E d) (i : ι) : ℝ := exp (-(sqDist a m i)/τ)

def total (τ : ℝ) (m : κ → E d) := ∑ i, weight a τ m i

omit [Fintype ι] in
theorem sqDist_zero (i : ι) : sqDist a 0 i = ∑ j, ‖a j i‖^2 := by simp [sqDist]

omit [Fintype ι] in
theorem component_le (m : κ → E d) (i : ι) (j : κ) :
    ‖a j i-m j‖^2 ≤ sqDist a m i :=
  Finset.single_le_sum (f := fun k => ‖a k i-m k‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)

omit [Fintype ι] in
theorem norm_le (m : κ → E d) (i : ι) (h : sqDist a m i ≤ K) (j : κ) :
    ‖a j i-m j‖ ≤ √K :=
  le_sqrt_of_sq_le ((component_le a m i j).trans h)

omit [Fintype ι] in
theorem outside {m : κ → E d} (far : m ∉ Metric.closedBall 0 (2*√K)) (i : ι)
    (h : sqDist a 0 i ≤ K) : K ≤ sqDist a m i := by
  by_contra! ht
  apply far
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have b := norm_le a 0 i h j
  rw [Pi.zero_apply,sub_zero] at b
  have e := norm_sub_le_norm_sub_add_norm_sub (0:E d) (a j i) (m j)
  rw [zero_sub,zero_sub,norm_neg,norm_neg] at e
  linarith only [b,e,norm_le a m i ht.le j]

theorem continuous_total (τ : ℝ) : Continuous (total a τ) := by
  unfold total weight sqDist
  fun_prop

theorem maximize (bound : ∀ i, ∑ j, ‖a j i‖^2 ≤ K) (tp : 0 < τ) :
    ∃ m, ∀ y, total a τ y ≤ total a τ m := by
  let C := Metric.closedBall (0 : κ → E d) (2*√K)
  have z : (0 : κ → E d) ∈ C := Metric.mem_closedBall_self (by positivity)
  obtain ⟨m,_,h⟩ := (isCompact_closedBall _ _).exists_isMaxOn
    (show C.Nonempty from ⟨0,z⟩) (continuous_total a τ).continuousOn
  refine ⟨m, fun y => ?_⟩
  by_cases hy : y ∈ C
  · exact h hy
  apply le_trans _ (h z)
  refine Finset.sum_le_sum (fun i _ => ?_)
  have k := (sqDist_zero a i).trans_le (bound i)
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right
    (neg_le_neg (k.trans (outside a hy i k))) tp.le)

end Tilting

end BabaiDiameter.LogLog.Bridge
