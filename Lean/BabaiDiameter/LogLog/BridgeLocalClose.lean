import BabaiDiameter.LogLog.BridgeLocalSelection

/-! Displacement bounds for every admissible choice of local parameters. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {G : Type} [Group G] [Fintype G] {d : ℕ} {σ ε t : ℝ}

namespace Scale

theorem radius_half (s : Scale) : s.ρ ≤ s.power 1152/2 := by
  have b : s.ρ * s.R ≤ s.power 1152 := by
    rw [ρ,s.power_R]
    exact s.power_mono (by decide)
  linarith only [b,mul_le_mul_of_nonneg_left s.R_large s.ρp.le,s.ρp]

theorem Window.distance {s : Scale} (h : s.Window σ ε t) {x : ℝ}
    (b : ε/σ^2 * x^2 ≤ 50000*s.J/log s.R) :
    x ≤ s.power 1152/2 := by
  have p := h.ep
  have q := h.sp
  have r := s.log_pos
  have j := s.Jp
  have a : ε * x^2 ≤ 50000 * σ^2 * s.J := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos q)] at b
    have v : 50000*s.J/log s.R ≤ 50000*s.J := by
      apply div_le_self (by positivity)
      linarith only [s.log_large]
    linarith only [b,mul_le_mul_of_nonneg_right v (sq_nonneg σ)]
  have k : x^2 ≤ 50000 * s.power 2303 := by
    have m : ε * x^2 ≤ 50000*s.power 2302 := by linarith only [h.high_square,a]
    have n := mul_le_mul ((h.inv).trans s.A_le) m (mul_nonneg p.le (sq_nonneg _)) s.Rp.le
    rw [inv_mul_cancel_left₀ p.ne',mul_left_comm,mul_comm s.R,s.power_R] at n
    exact n
  have c : x^2 ≤ (s.power 1152 / 2)^2 := by
    rw [div_pow,s.power_sq]
    have e := mul_le_mul_of_nonneg_left s.R_large (s.power_pos 2303).le
    rw [s.power_R] at e
    linarith only [k,e,s.power_pos 2303]
  exact le_of_sq_le_sq c (half_pos (s.power_pos _)).le

end Scale

namespace Frame
variable (s : Frame G d)

theorem solve_close (h : s.Admissible σ ε t) :
    ‖s.K.solve s.N.c ε t s.w-s.w‖ ≤ s.N.power 1152/2 := by
  apply h.1.distance
  exact (le_add_of_nonneg_left (s.K.trace_nonneg s.N.cp h.1.tp _)).trans h.2

theorem center_close (h : s.Admissible σ ε t) :
    ‖s.K.solve s.N.c ε t s.w-s.orbit.p‖ ≤ s.N.power 1152 := by
  have k : ‖s.w-s.orbit.p‖ ≤ s.N.power 1152/2 := by
    rw [norm_sub_rev]
    exact s.orbit.p_close.trans s.N.radius_half
  apply (norm_sub_le_norm_sub_add_norm_sub _ s.w _).trans
  linarith only [k,s.solve_close h]

theorem B_close (h : s.Admissible σ ε t) :
    ‖s.K.B s.N.c ε t s.w-s.w‖ ≤ s.N.power 1152/2 := by
  rw [s.K.B_displacement s.N.cp h.1.ep]
  exact (mul_le_of_le_one_left (norm_nonneg _) h.1.e1).trans (s.solve_close h)

end Frame

end BabaiDiameter.LogLog.Bridge
