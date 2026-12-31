import BabaiDiameter.LogLog.BridgeIntervalCommutator

/-! The random Taylor error at one step, with an arbitrary incoming linear map. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v w : E d} {L : List (Step G d)}

def rayError (F : E d → E d) (D : E d →L[ℝ] E d) (x : E d)
    (A : E d →L[ℝ] E d) (r : ℝ) (b : E d) := F (x+r • A b) - F x - r • D (A b)

theorem Step.direction_error (a : Step G d) (eqn : a.s.N = N)
    {r : ℝ} (rp : 0 < r) (hi : r ≤ N.R^(0.4:ℝ))
    (x : E d) (near : ‖x‖ ≤ 100*N.R^(0.001:ℝ)*r)
    (A : E d →L[ℝ] E d) (op : ‖A‖ ≤ N.R^(0.001:ℝ))
    {ι : Type} [Fintype ι] (μ : Law ι) (b : ι → E d)
    (proxy : Proxy μ b (N.R^45/N.J)) (bounded : ∀ i, ‖b i‖ ≤ 100) :
    √(μ.ex (fun i => ‖rayError a.map a.data.2 x A r (b i)‖^2)) ≤ r/N.power 200 := by
  subst N
  apply sqrt_le_iff.mpr
  refine ⟨(div_pos rp (a.s.N.power_pos _)).le, ?_⟩
  have hx : ‖a.s.w+x-a.s.w‖ ≤ 100*a.s.N.R^(0.001:ℝ)*r := by
    rw [add_sub_cancel_left]
    exact near
  simp only [rayError,map,sub_sub_sub_cancel_right,← add_assoc,a.s.N.power_eq]
  exact direction_step a.s a.into a.adm rp hi (a.s.w+x) hx A op μ b proxy bounded

namespace Path
omit [Fintype G] in
theorem ray_sum (F H : E d → E d) (C D : E d →L[ℝ] E d)
    (x : E d) (A : E d →L[ℝ] E d) (r : ℝ) (b : E d) :
    ‖rayError (F ∘ H) (C.comp D) x A r b‖ ≤
      ‖rayError F C (H x) (D.comp A) r b‖ +
      ‖F (H (x+r • A b))-F (H x+r • D (A b))‖ := by
  have h := norm_add_le (rayError F C (H x) (D.comp A) r b)
    (F (H (x+r • A b))-F (H x+r • D (A b)))
  apply le_of_eq_of_le _ h
  congr 1
  simp only [rayError,Function.comp_apply,ContinuousLinearMap.comp_apply]
  abel

theorem ray_transport (p : Path N U v w L) (H : E d → E d) (D : E d →L[ℝ] E d)
    (x : E d) (A : E d →L[ℝ] E d) (r : ℝ) (b : E d) :
    ‖applyPath L (H (x+r • A b))-applyPath L (H x+r • D (A b))‖ ≤
      pathFactor N L * ‖rayError H D x A r b‖ := by
  rw [rayError,sub_sub]
  exact p.lipschitz _ _

end Path

end BabaiDiameter.LogLog.Bridge
