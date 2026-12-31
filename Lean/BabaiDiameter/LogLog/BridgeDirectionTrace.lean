import BabaiDiameter.LogLog.BridgeDirectionScales

/-! Trace control for all inverse images visited by the Taylor segments. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Scale

theorem solve_near_scale (N : Scale) : 3*N.A*N.T ≤ N.power 1155 := by
  have a := mul_le_mul_of_nonneg_right N.A_le N.Tp.le
  rw [mul_comm N.R, T, N.power_R] at a
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 3)).trans
    (N.power_absorb (by linarith only [N.R_large]) 1154)

namespace Window
variable {N : Scale} {σ ε t : ℝ} (w : N.Window σ ε t)
include w

theorem trace_term {y : ℝ} (h : y ≤ N.power 1155) :
    y / √t * √N.J ≤ N.power 6 * N.J := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (sqrt_pos.mpr w.tp)]
  have a := mul_le_mul_of_nonneg_left w.time_root (N.power_pos 5).le
  rw [N.power_mul] at a
  calc
    _ ≤ N.power 5 * (2*√t*√N.J) * √N.J :=
      mul_le_mul_of_nonneg_right (h.trans a) (sqrt_nonneg _)
    _ = (2*N.power 5)*N.J*√t := by
      rw [mul_assoc, mul_assoc, ← sq, sq_sqrt N.Jp.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (N.power_absorb (by linarith only [N.R_large]) 5) N.Jp.le) (sqrt_nonneg _)

theorem trace_estimate {y : ℝ} (h : y ≤ N.power 1155) :
    10000 * (N.ρ/√t * √N.J + (y/√t * √N.J+N.J)/N.ξ) ≤ N.power 8 * N.J := by
  have u := w.trace_term (show N.ρ ≤ N.power 1155 from N.power_mono (by decide : 1135 ≤ 1155))
  have v := w.trace_term h
  have p := N.power_mono (by decide : 1 ≤ 6)
  rw [N.power_one] at p
  have z := mul_le_mul_of_nonneg_right (N.R1.trans p) N.Jp.le
  have q := mul_le_mul_of_nonneg_right (N.power_mono (by decide : 6 ≤ 7)) N.Jp.le
  have b : (y / √t * √N.J + N.J) / N.ξ ≤ 2 * N.power 7 * N.J := by
    rw [div_eq_mul_inv]
    have k : y / √t * √N.J + N.J ≤ 2 * N.power 6 * N.J := by linarith only [v,z]
    apply (mul_le_mul k (N.ξ_inv.trans N.A_le) (inv_nonneg.mpr N.ξp.le)
      (mul_nonneg (mul_nonneg (by norm_num) (N.power_pos _).le) N.Jp.le)).trans_eq
    rw [mul_right_comm, mul_assoc 2, N.power_R]
  have k := mul_le_mul_of_nonneg_right
    (N.power_absorb (by linarith only [N.R_large] : 30000 ≤ N.R) 7) N.Jp.le
  linarith only [u,q,b,k]

end Window
end Scale

namespace Frame
variable {G : Type} [Group G] [Fintype G] {d : ℕ} (s : Frame G d) {σ ε t : ℝ}

theorem solve_trace (into : s.orbit.Cover) (adm : s.Admissible σ ε t)
    {x : E d} (hx : ‖x-s.w‖ ≤ s.N.power 3) :
    LinearMap.trace ℝ (E d) (s.K.D s.N.c t (s.K.solve s.N.c ε t x)).toLinearMap ≤
      s.N.power 8*s.N.J := by
  have near := s.solve_near adm (hx.trans (s.N.power_mono (by decide : 3 ≤ 1153)))
  have hs : s.N.L ≤ s.orbit.L + 3*s.orbit.T := by
    change s.N.L ≤ s.N.L + 3*s.N.T
    linarith only [s.N.Tp]
  exact (s.K.nearby s.center_mem s.N.ρp.le s.N.ξp s.N.ξ1
    (show s.N.c = 1+s.N.ξ from rfl) adm.1.tp (s.orbit.Z_nonneg into)
    (s.orbit.Z_integrable into) s.N.entropy (s.orbit.Z_mean into)
    (s.orbit.hull_control into hs) (s.K.solve s.N.c ε t x)).trans
    (adm.1.trace_estimate (near.trans s.N.solve_near_scale))

end Frame

end BabaiDiameter.LogLog.Bridge
