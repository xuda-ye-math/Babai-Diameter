import BabaiDiameter.LogLog.BridgeDirectionTrace

/-! Cost of sampling the nearby derivative at a displaced mean. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Scale

theorem trace_cost (N : Scale) {x : ℝ} (h : x ≤ N.power 8 * N.J) :
    2*x / (N.samples:ℝ) ≤ N.J / N.power 490 := by
  have n := N.samples_lower
  rw [div_le_div_iff₀ ((N.power_pos _).trans_le n) (N.power_pos _)]
  have p : 2*(N.power 8 * N.power 490) ≤ (N.samples:ℝ) := by
    rw [N.power_mul]
    exact (N.power_absorb (by linarith only [N.R_large]) 498).trans
      ((N.power_mono (by decide : 499 ≤ 500)).trans n)
  have a := mul_le_mul_of_nonneg_right h (N.power_pos 490).le
  linarith only [a,mul_le_mul_of_nonneg_left p N.Jp.le]

theorem observation_cost (N : Scale) :
    4 * (128 * (N.power 49 / N.J) * (3 * (N.J / N.power 490))) ≤ 1 / N.power 400 := by
  have e : 4 * (128 * (N.power 49 / N.J) * (3 * (N.J / N.power 490))) =
      1536 * N.power 49 / N.power 490 := by
    have := N.Jp
    have := N.power_pos 490
    field_simp
    ring
  rw [e,div_le_div_iff₀ (N.power_pos _) (N.power_pos _),mul_assoc, N.power_mul,one_mul]
  exact (N.power_absorb (by linarith only [N.R_large]) 449).trans
    (N.power_mono (by decide : 450 ≤ 490))

namespace Window
variable {N : Scale} {σ ε t : ℝ} (w : N.Window σ ε t)
include w

theorem shift_cost {r : ℝ} (h : r ≤ N.power 511) :
    r / t ≤ N.J / N.power 490 := by
  rw [div_le_div_iff₀ w.tp (N.power_pos _)]
  have a := mul_le_mul_of_nonneg_right h (N.power_pos 490).le
  rw [N.power_mul] at a
  have b := N.power_absorb (by linarith only [N.R_large] : 2 ≤ N.R) 1001
  have c := N.power_mono (by decide : 1002 ≤ 2300)
  norm_num only [Nat.reduceAdd] at a b
  linarith only [a,b,c,w.time_lower]

theorem shift_product_cost {u y : ℝ} (hu : u ≤ N.power 501) (yp : 0 ≤ y) (hy : y ≤ N.power 5) :
    u*y^2 / t ≤ N.J / N.power 490 := by
  apply w.shift_cost
  have h := mul_le_mul hu (pow_le_pow_left₀ yp hy 2) (sq_nonneg _) (N.power_pos _).le
  rwa [N.power_sq, N.power_mul] at h

end Window
end Scale

namespace Frame

variable {G : Type} [Group G] [Fintype G] {d : ℕ} (s : Frame G d) {σ ε t : ℝ}

theorem sample_cost (into : s.orbit.Cover) (adm : s.Admissible σ ε t)
    {x : E d} (hx : ‖x-s.w‖ ≤ s.N.power 3) :
    let y := s.K.solve s.N.c ε t x
    let a := s.K.solve s.N.c ε t s.w
    (s.N.samples:ℝ)/t*‖y-a‖^2 + hs2 (s.K.D s.N.c t y - s.K.D s.N.c t a) +
    2*LinearMap.trace ℝ (E d) (s.K.D s.N.c t y).toLinearMap/(s.N.samples:ℝ)
      ≤ 3*(s.N.J/s.N.power 490) := by
  intro y a
  have m : ‖y-a‖ ≤ s.N.power 5 :=
    (s.K.solve_dist s.N.cp adm.1.ep t x s.w).trans (adm.1.solve_motion (norm_nonneg _) hx)
  have c : s.N.c^2 ≤ s.N.power 501 := by
    have j := s.N.power_mono (by decide : 1 ≤ 501)
    rw [s.N.power_one] at j
    exact (pow_le_pow_left₀ s.N.cp.le s.N.c2 2).trans (by linarith only [j,s.N.R_large])
  have h := adm.1.shift_product_cost s.N.samples_upper (norm_nonneg _) m
  have e := (s.K.D_dist s.N.cp.le adm.1.tp y a).trans
    (adm.1.shift_product_cost c (norm_nonneg _) m)
  have g := s.N.trace_cost (s.solve_trace into adm hx)
  rw [div_mul_eq_mul_div]
  linarith only [h,e,g]

end Frame

end BabaiDiameter.LogLog.Bridge
