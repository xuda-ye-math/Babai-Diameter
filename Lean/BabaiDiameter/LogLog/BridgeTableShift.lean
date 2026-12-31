import BabaiDiameter.LogLog.BridgeTableScale

/-! Passing to a shifted test list incurs only a small error increment. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Road

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

open scoped Classical

theorem tol_slack (N : Scale) {f : ℝ} (fp : 0 < f) (i : ℕ) :
    10*(√f/N.R^250) ≤ tol N f i := by
  have b := N.room_gain (by decide : 87+1 ≤ 250)
    (by linarith only [N.R_large] : 10 ≤ N.R) (sqrt_pos.mpr fp).le
  exact b.trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_left (sqrt_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10)))
    (pow_nonneg N.Rp.le _))

theorem tol_test (N : Scale) {f : ℝ} (fp : 0 < f) (tm : (10:ℝ)^N.m ≤ N.R)
    {i : ℕ} (hi : i ≤ N.m) : tol N f i + 2*(√f/N.R^250) ≤ √f/N.R^84 := by
  have b := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) hi).trans tm
  have a : tol N f i ≤ √f/N.R^86 := by
    rw [tol,mul_div_assoc]
    exact N.room_gain (by decide) b (sqrt_nonneg _)
  have c := N.room_gain (by decide : 84+1 ≤ 86)
    (by linarith only [N.R_large] : 2 ≤ N.R) (sqrt_nonneg f)
  linarith only [a,c,tol_slack N fp i,div_nonneg (sqrt_nonneg f) (pow_nonneg N.Rp.le 250)]

variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v : E d} {f : ℝ}
variable (p : Road N U v f)

theorem test_shift (fp : 0 < f) {i : ℕ} (hi : i ≤ N.m) (F : Finset G)
    (t : G) (short : ‖U t v-v‖ ≤ 1) :
    ∀ y ∈ p.table i (F ∪ F.image (fun a => a*t)) (4/5),
      y ∈ p.table i F 1 ∧ t*y*t⁻¹ ∈ p.table i F 1 := by
  intro y hy
  obtain ⟨e,m⟩ := p.mem_table.mp hy
  have h := p.lip 0 i (Nat.zero_le _) hi t
  rw [p.start] at h
  have b : ‖U t (p.z i)-p.z i‖ ≤ N.R :=
    h.trans ((mul_le_of_le_one_right N.growth_pos.le short).trans N.growth_le)
  constructor
  · refine p.mem_table.mpr ⟨fun j hj k => ?_,fun a ha => m a (Finset.mem_union_left _ ha)⟩
    linarith only [e j hj k,tol_nonneg N f i]
  · refine p.mem_table.mpr ⟨fun j hj k => ?_,fun a ha => ?_⟩
    · apply (p.err_conj i j hj k t y b).trans
      linarith only [e j hj k,tol_slack N fp i]
    · rw [show a*(t*y*t⁻¹)*a⁻¹ = a*t*y*(a*t)⁻¹ by group]
      exact m _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))

end BabaiDiameter.LogLog.Bridge.Road
