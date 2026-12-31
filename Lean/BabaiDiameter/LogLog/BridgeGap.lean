import BabaiDiameter.LogLog.BridgeHullSpread

/-! Scale separation for the inner and outer comparison hulls. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Scale
variable (s : Scale)

theorem wide : s.T ≤ s.L/2 := by linarith only [s.length,s.Tp]

theorem rho_T : s.ρ ≤ s.T := by linarith only [s.tiny,s.ρp]

theorem gap : 67*s.A^2*s.T < s.ξ*s.L/4 := by
  have r : 268 < s.A^7 := by
    have a := pow_le_pow_right₀ s.A1 (show 1 ≤ 7 by decide)
    rw [pow_one] at a
    linarith only [a,s.A_big]
  have b : 268*s.A^3 < s.A^10 := by
    have a := mul_lt_mul_of_pos_right r (pow_pos s.Ap 3)
    rw [← pow_add] at a
    exact a
  have g := mul_le_mul_of_nonneg_left s.ξ_inv (sq_nonneg s.A)
  have m := mul_lt_mul_of_pos_right b s.Tp
  rw [L,← s.A_sqrt,lt_div_iff₀ (by norm_num : (0:ℝ) < 4),← inv_mul_lt_iff₀ s.ξp]
  linarith only [m,mul_le_mul_of_nonneg_right g s.Tp.le]

theorem A_T : s.T ≤ s.A * s.T := le_mul_of_one_le_left s.Tp.le s.A1

theorem A2_T : s.A * s.T ≤ s.A^2 * s.T := by
  apply mul_le_mul_of_nonneg_right _ s.Tp.le
  rw [sq]
  exact le_mul_of_one_le_right s.Ap.le s.A1

theorem bound_spread {u v : ℝ} (hu : u ≤ 3*s.A*s.T) (hv : v ≤ s.T) :
    s.ρ + 2*s.c/s.ξ * (u+10*v) ≤ 53*s.A^2*s.T := by
  have pos := s.ξp
  have cp := s.cp
  have a : 2*s.c/s.ξ ≤ 4*s.A := by
    rw [div_eq_mul_inv]
    exact mul_le_mul (by linarith only [s.c2]) s.ξ_inv (by positivity) (by norm_num)
  have b : u+10*v ≤ 13*s.A*s.T := by linarith only [hu,hv,s.A_T]
  have m := mul_le_mul_of_nonneg_left b (show 0 ≤ 2*s.c/s.ξ by positivity)
  have n := mul_le_mul_of_nonneg_right a (show 0 ≤ 13*s.A*s.T from
    mul_nonneg (mul_nonneg (by norm_num) s.Ap.le) s.Tp.le)
  linarith only [s.rho_T,s.A_T,s.A2_T,m,n]

theorem gap_far {u v r h : ℝ} (hu : u ≤ 3*s.A*s.T) (hv : v ≤ s.T)
    (hr : s.L/2 < r) (hh : h ≤ 53*s.A^2*s.T) :
    s.c*u + 4*s.c*v + h < s.ξ*r/2 := by
  have a := mul_le_mul hu s.c2 s.cp.le (by have := s.Ap; have := s.Tp; positivity)
  have b := mul_le_mul hv s.c2 s.cp.le s.Tp.le
  linarith only [a,b,hh,s.gap,s.A_T,s.A2_T,mul_lt_mul_of_pos_left hr s.ξp]

end Scale

namespace Frame
variable {G : Type} [Group G] [Fintype G] {d : ℕ} (s : Frame G d)
  {σ ε t : ℝ} {x : E d}

theorem solve_near (h : s.Admissible σ ε t) (hx : ‖x-s.w‖ ≤ s.N.T) :
    ‖s.K.solve s.N.c ε t x - s.orbit.p‖ ≤ 3*s.N.A*s.N.T := by
  have a := s.K.solve_dist s.N.cp h.1.ep t x s.w
  have v : (1+ε)/ε ≤ 2*s.N.A := by
    rw [div_eq_mul_inv]
    exact mul_le_mul (by linarith only [h.1.e1]) h.1.inv (inv_nonneg.mpr h.1.ep.le) (by norm_num)
  have b := a.trans (mul_le_mul v hx (norm_nonneg _)
    (mul_nonneg (by norm_num) s.N.Ap.le))
  have m : s.N.power 1152 ≤ s.N.T := s.N.power_mono (by decide)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (s.K.solve s.N.c ε t s.w) _).trans
  linarith only [s.center_close h,b,m,s.N.A_T]

end Frame

end BabaiDiameter.LogLog.Bridge
