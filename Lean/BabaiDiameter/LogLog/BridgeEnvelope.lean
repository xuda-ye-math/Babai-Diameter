import BabaiDiameter.LogLog.BridgeInverse

/-! The value at the inverse point is the minimum of the penalized
potential. Its deviation from any trial value is quadratically bounded. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Body
variable {d : ℕ} (K : Body d) {c ε : ℝ}

def P (c t : ℝ) (w y : E d) := K.energy c t y - ⟪y,w⟫ + ‖w‖^2/(2*c)

def value (c ε t : ℝ) (w y : E d) :=
  K.P c t w y + ε * ‖y-w‖^2/2

def minimum (c ε : ℝ) (w : E d) (t : ℝ) :=
  K.value c ε t w (K.solve c ε t w)

theorem value_step (hc : 0 < c) (he : 0 < ε) (t : ℝ) (w v : E d) :
    let y := K.solve c ε t w
    K.value c ε t w (y+v) - K.minimum c ε w t =
      K.energy c t (y+v) - K.energy c t y - ⟪K.smooth c t y,v⟫ + ε * ‖v‖^2/2 := by
  intro y
  have eq : ⟪K.smooth c t y + ε • y,v⟫ = ⟪(1+ε) • w,v⟫ :=
    congrArg (fun z => ⟪z,v⟫) (K.solve_equation hc he t w)
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left] at eq
  change K.value c ε t w (y+v) - K.value c ε t w y = _
  unfold value P
  rw [show y+v-w = (y-w)+v by abel,norm_add_sq_real,inner_sub_left,inner_add_left,
    real_inner_comm w v]
  linarith only [eq]

theorem value_bounds (hc : 0 < c) (he : 0 < ε) (t : ℝ) (w z : E d) :
    0 ≤ K.value c ε t w z - K.minimum c ε w t ∧
    K.value c ε t w z - K.minimum c ε w t ≤
      (c+ε/2) * ‖z-K.solve c ε t w‖^2 := by
  let y := K.solve c ε t w
  have e := K.value_step hc he t w (z-y)
  have a := K.energy_lower hc t y (z-y)
  have b := K.energy_remainder hc t y (z-y)
  rw [Real.norm_eq_abs,abs_le] at b
  dsimp only [y] at e a b
  rw [add_sub_cancel] at e a b
  constructor
  · linarith only [e,a,mul_nonneg he.le (sq_nonneg ‖z-K.solve c ε t w‖)]
  · linarith only [e,b.2]

theorem minimum_le (hc : 0 < c) (he : 0 < ε) (t : ℝ) (w z : E d) :
    K.minimum c ε w t ≤ K.value c ε t w z :=
  sub_nonneg.mp (K.value_bounds hc he t w z).1

theorem B_displacement (hc : 0 < c) (he : 0 < ε) (t : ℝ) (x : E d) :
    ‖K.B c ε t x - x‖ = ε * ‖K.solve c ε t x - x‖ := by
  have e : K.B c ε t x - x = ε • (x-K.solve c ε t x) := by
    rw [eq_sub_of_add_eq (K.B_equation hc he t x),add_smul,one_smul,smul_sub]
    abel
  rw [e,norm_smul,Real.norm_of_nonneg he.le,norm_sub_rev]

end Body

end BabaiDiameter.LogLog.Bridge
