import BabaiDiameter.LogLog.BridgeMinimum

/-! The unique inverse point and its stability in the target and the
smoothing variance. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

theorem shift_norm_lower {u v : E d} (h : 0 ≤ ⟪u,v⟫) (ε : ℝ) :
    ε * ‖u‖ ≤ ‖v + ε • u‖ := by
  by_cases z : u = 0
  · rw [z,norm_zero,mul_zero]
    exact norm_nonneg _
  have b := real_inner_le_norm u (v+ε • u)
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at b
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr z)).mp
  linarith only [b,h]

namespace Body
variable (K : Body d) {c ε : ℝ}

def solve (c ε t : ℝ) (x : E d) : E d :=
  Function.invFun (fun y => K.smooth c t y + ε • y) ((1+ε) • x)

def B (c ε t : ℝ) (x : E d) : E d := K.smooth c t (K.solve c ε t x)

theorem solve_equation (hc : 0 < c) (he : 0 < ε) (t : ℝ) (x : E d) :
    K.smooth c t (K.solve c ε t x) + ε • K.solve c ε t x = (1+ε) • x :=
  Function.invFun_eq (K.solve_exists hc he t _)

theorem B_equation (hc : 0 < c) (he : 0 < ε) (t : ℝ) (x : E d) :
    K.B c ε t x + ε • K.solve c ε t x = (1+ε) • x := K.solve_equation hc he t x

theorem strong (hc : 0 < c) (ε t : ℝ) (y z : E d) :
    ε * ‖y-z‖ ≤ ‖(K.smooth c t y+ε • y) - (K.smooth c t z+ε • z)‖ := by
  apply (shift_norm_lower (K.smooth_mono hc t y z) ε).trans_eq
  rw [smul_sub,sub_add_sub_comm]

theorem solve_iff (hc : 0 < c) (he : 0 < ε) (t : ℝ) (x y : E d) :
    K.smooth c t y + ε • y = (1+ε) • x ↔ y = K.solve c ε t x := by
  constructor
  · intro h
    have a := K.strong hc ε t y (K.solve c ε t x)
    rw [h,K.solve_equation hc he,sub_self,norm_zero] at a
    by_contra ne
    exact (mul_pos he (norm_sub_pos_iff.mpr ne)).not_ge a
  · rintro rfl
    exact K.solve_equation hc he t x

theorem solve_dist (hc : 0 < c) (he : 0 < ε) (t : ℝ) (x y : E d) :
    ‖K.solve c ε t x-K.solve c ε t y‖ ≤ (1+ε)/ε * ‖x-y‖ := by
  have a := K.strong hc ε t (K.solve c ε t x) (K.solve c ε t y)
  rw [K.solve_equation hc he,K.solve_equation hc he,← smul_sub,norm_smul,
    Real.norm_of_nonneg (show 0 ≤ 1+ε by positivity)] at a
  rw [div_mul_eq_mul_div,le_div_iff₀ he,mul_comm _ ε]
  exact a

theorem solve_continuous (hc : 0 < c) (he : 0 < ε) (t : ℝ) :
    Continuous (K.solve c ε t) := by
  have l : LipschitzWith ⟨(1+ε)/ε,by positivity⟩ (K.solve c ε t) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm,dist_eq_norm]
    exact K.solve_dist hc he t x y
  exact l.continuous

theorem solve_time_dist (hc : 0 < c) (he : 0 < ε) (x : E d) (s t : ℝ) :
    ‖K.solve c ε s x-K.solve c ε t x‖ ≤
      ‖K.smooth c s (K.solve c ε t x)-K.smooth c t (K.solve c ε t x)‖ / ε := by
  have a := K.strong hc ε s (K.solve c ε s x) (K.solve c ε t x)
  rw [K.solve_equation hc he,← K.solve_equation hc he t x,add_sub_add_right_eq_sub,norm_sub_rev
    (K.smooth c t _)] at a
  rw [le_div_iff₀ he,mul_comm _ ε]
  exact a

end Body

end BabaiDiameter.LogLog.Bridge
