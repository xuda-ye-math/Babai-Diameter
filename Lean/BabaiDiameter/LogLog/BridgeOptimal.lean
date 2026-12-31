import BabaiDiameter.LogLog.BridgeObjective

/-! The translation stationarity condition follows from the quadratic
tangent inequality. A one-sided increment at the chosen scale controls
both the radial slope and the squared translation cost. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Region

variable {d : ℕ} (s : Region d) {k t L : ℝ} {u : E d}

theorem stationary (ht : 0 ≤ t)
    (low : ∀ z : E d, s.objective k (t,u) ≤ s.objective k (t,z)) :
    (s.stretch t).mean 1 u - u = penalty t • u := by
  let w := (s.stretch t).mean 1 u - u - penalty t • u
  have bound (v : E d) : ⟪w,v⟫ ≤ ‖v‖^2 := by
    have a := low (u+v)
    simp only [objective,profile,volumeAt,norm_add_sq_real] at a
    have b := (s.stretch t).lower zero_lt_one u (u+v)
    simp only [potential,one_pow,one_mul,add_sub_cancel_left] at b
    unfold w
    rw [inner_sub_left,real_inner_smul_left]
    linarith only [a,b,mul_le_mul_of_nonneg_right (penalty_le_one ht) (sq_nonneg ‖v‖)]
  have c := bound ((1/2:ℝ) • w)
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_of_nonneg
    (show (0:ℝ) ≤ 1/2 by norm_num)] at c
  apply sub_eq_zero.mp
  change w = 0
  by_contra h
  linarith only [c,sq_pos_of_pos (norm_pos_iff.mpr h)]

def gain (t : ℝ) (u : E d) (h : ℝ) :=
  s.radial t u h + penalty t * (1 - exp (-h/100)) * ‖u‖^2/2

theorem increment (h : ℝ) (low : s.objective k (t,u) ≤ s.objective k (t+h,u)) :
    s.gain t u h ≤ k*h := by
  have e : penalty (t+h) = penalty t * exp (-h/100) := by
    unfold penalty
    rw [← exp_add]
    congr 1
    ring
  simp only [objective,e] at low
  unfold gain
  linarith only [low,s.radial_bound t h u]

theorem derivative_gain (t : ℝ) (u : E d) :
    HasDerivAt (s.gain t u) (s.slope t u + penalty t * ‖u‖^2/200) 0 := by
  have h := (s.radial_derivative t u).fun_add
    (((((((hasDerivAt_id' (0:ℝ)).neg.div_const 100).exp).const_sub 1).const_mul
      (penalty t)).mul_const (‖u‖^2)).div_const 2)
  convert h using 1
  · rfl
  norm_num
  ring

theorem derivative_bound (ht : 0 ≤ t) (tl : t < L)
    (low : ∀ v ∈ Icc (0:ℝ) L, s.objective k (t,u) ≤ s.objective k (v,u)) :
    s.slope t u + penalty t * ‖u‖^2/200 ≤ k := by
  apply le_of_tendsto (s.derivative_gain t u).tendsto_slope_zero_right
  have small : ∀ᶠ h in 𝓝[>] (0:ℝ), h < L-t :=
    (eventually_lt_nhds (sub_pos.mpr tl)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,small] with h hp hb
  have pos : 0 < h := hp
  have e : s.gain t u 0 = 0 := by simp [gain,s.radial_zero]
  rw [zero_add,e,sub_zero,smul_eq_mul,inv_mul_le_iff₀ pos,mul_comm h]
  exact s.increment h (low _ ⟨add_nonneg ht pos.le,by linarith⟩)

end Region

end BabaiDiameter.LogLog.Bridge
