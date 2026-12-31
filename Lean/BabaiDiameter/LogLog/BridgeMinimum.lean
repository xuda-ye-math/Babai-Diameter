import BabaiDiameter.LogLog.BridgeCalculus

/-! A strictly penalized source potential attains its minimum. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Body
variable {d : ℕ} (K : Body d) {c ε : ℝ}

theorem energy_lower (hc : 0 < c) (t : ℝ) (y v : E d) :
    ⟪K.smooth c t y,v⟫ ≤ K.energy c t (y+v)-K.energy c t y := by
  unfold smooth energy
  rw [real_inner_comm v,← integral_inner (K.V_int _ _ _),
    ← integral_sub (K.phi_int c (affine_L2 (y+v) √t)) (K.phi_int c (affine_L2 y √t))]
  apply integral_mono ((K.V_int c √t y).const_inner (𝕜:=ℝ) v)
    ((K.phi_int c (affine_L2 (y+v) √t)).sub' (K.phi_int c (affine_L2 y √t)))
  intro z
  dsimp only
  rw [real_inner_comm (K.V c _) v,add_right_comm y v]
  exact K.phi_lower hc _ _

def cost (c ε t : ℝ) (w y : E d) :=
  K.energy c t y + ε * ‖y‖^2/2 - ⟪w,y⟫

theorem cost_gradient (hc : 0 < c) (he : 0 < ε) (t : ℝ) (w y : E d) :
    HasGradientAt (K.cost c ε t w) (K.smooth c t y + ε • y - w) y := by
  rw [hasGradientAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleO_nhds_zero]
  apply quadratic_remainder (c+ε/2)
  intro v
  simp only [cost,InnerProductSpace.toDual_apply_apply,inner_add_right,inner_add_left,
    inner_sub_left,real_inner_smul_left,norm_add_sq_real,Real.norm_eq_abs]
  have b := K.energy_remainder hc t y v
  rw [Real.norm_eq_abs,abs_le] at b
  rw [abs_le]
  constructor <;> linarith only [b.1,b.2,mul_nonneg he.le (sq_nonneg ‖v‖)]

theorem cost_bounded (hc : 0 < c) (he : 0 < ε) (t : ℝ) (w y : E d)
    (h : K.cost c ε t w y ≤ K.cost c ε t w 0) :
    ‖y‖ ≤ 2 * ‖w-K.smooth c t 0‖ / ε := by
  by_cases hy : y = 0
  · rw [hy,norm_zero]
    positivity
  have a := K.energy_lower hc t 0 y
  rw [zero_add] at a
  have b := real_inner_le_norm (w-K.smooth c t 0) y
  rw [inner_sub_left] at b
  simp only [cost,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
    zero_div,add_zero,inner_zero_right,sub_zero] at h
  rw [le_div_iff₀ he]
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hy)).mp
  linarith only [a,b,h]

theorem cost_minimum (hc : 0 < c) (he : 0 < ε) (t : ℝ) (w : E d) :
    ∃ y, ∀ z, K.cost c ε t w y ≤ K.cost c ε t w z := by
  let r := 2 * ‖w-K.smooth c t 0‖ / ε
  have m : (0:E d) ∈ Metric.closedBall 0 r := Metric.mem_closedBall_self (by unfold r; positivity)
  have cont : Continuous (K.cost c ε t w) :=
    continuous_iff_continuousAt.mpr fun y => (K.cost_gradient hc he t w y).hasFDerivAt.continuousAt
  obtain ⟨y,_,low⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨0,m⟩ cont.continuousOn
  refine ⟨y,fun z => ?_⟩
  by_cases h : K.cost c ε t w z ≤ K.cost c ε t w 0
  · exact isMinOn_iff.mp low z (by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact K.cost_bounded hc he t w z h)
  · exact (isMinOn_iff.mp low 0 m).trans (not_le.mp h).le

theorem solve_exists (hc : 0 < c) (he : 0 < ε) (t : ℝ) (w : E d) :
    ∃ y, K.smooth c t y + ε • y = w := by
  obtain ⟨y,low⟩ := K.cost_minimum hc he t w
  have h : IsLocalMin (K.cost c ε t w) y := Eventually.of_forall low
  have b := h.hasFDerivAt_eq_zero (K.cost_gradient hc he t w y).hasFDerivAt
  refine ⟨y,sub_eq_zero.mp ?_⟩
  exact (InnerProductSpace.toDual ℝ (E d)).injective (b.trans (map_zero _).symm)

end Body

end BabaiDiameter.LogLog.Bridge
