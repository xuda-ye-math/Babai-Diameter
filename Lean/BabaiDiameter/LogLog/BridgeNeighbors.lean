import BabaiDiameter.LogLog.BridgeWinner

/-! Every short translate of a maximizing label lies within the
tolerance, so its rotated observation satisfies all short constraints. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Orbit

variable {G : Type} [Group G] {d : ℕ} (s : Orbit G d) {z : E d} {q h : G}

theorem neighbor_radius (w : s.Wins q z) (hh : h ∈ s.S) :
    q*h ∈ s.A (2*s.T) := by
  rw [two_mul]
  exact s.A_mul w.1 (s.S_in_T hh)

theorem neighbor_inner (w : s.Wins q z) (hh : h ∈ s.S) :
    ⟪s.b q,s.U q (s.b h)⟫ ≤ 3*s.T*s.ρ := by
  apply (real_inner_le_norm _ _).trans
  rw [LinearIsometryEquiv.norm_map,show 3*s.T*s.ρ = s.T*(3*s.ρ) by ring]
  exact mul_le_mul w.1 (s.b_short hh) (norm_nonneg _) s.Tp.le

theorem neighbor_square (w : s.Wins q z) (hh : h ∈ s.S) :
    ‖s.b (q*h)‖^2 - ‖s.b q‖^2 ≤ 9*s.T*s.ρ := by
  have ht : ‖s.b h‖ ≤ s.T := s.S_in_T hh
  have a := mul_le_mul ht (s.b_short hh) (norm_nonneg _) s.Tp.le
  rw [s.b_mul,norm_add_sq_real,LinearIsometryEquiv.norm_map]
  linarith only [a,s.neighbor_inner w hh]

theorem neighbor_noise (into : s.Cover) (hz : z ∈ s.good) (w : s.Wins q z) (hh : h ∈ s.S) :
    -⟪z,s.U q (s.b h)⟫ ≤ s.a*s.T*s.ρ := by
  have a := (neg_le_abs _).trans (s.noise_second into w.1 hh z)
  have b := mul_le_mul_of_nonneg_left (s.noise_scale hz) s.ρp.le
  linarith only [a,b,mul_nonneg s.ρp.le (sqrt_nonneg (s.ZNoise z))]

theorem neighbor_score (into : s.Cover) (hz : z ∈ s.good) (w : s.Wins q z) (hh : h ∈ s.S) :
    s.score q z - s.score (q*h) z ≤ 2*s.a^2*s.Λ := by
  have a := s.neighbor_noise into hz w hh
  have b := mul_le_mul_of_nonneg_left (s.neighbor_square w hh) s.ap.le
  have l := mul_le_mul_of_nonneg_left s.slack s.ap.le
  unfold score
  rw [← mul_sub,show 2*s.a^2*s.Λ = 2*s.a*(s.a*s.Λ) by ring,
    mul_le_mul_iff_right₀ (mul_pos (by norm_num) s.ap)]
  have eq : ⟪z,s.b (q*h)⟫ = ⟪z,s.b q⟫ + ⟪z,s.U q (s.b h)⟫ := by rw [s.b_mul,inner_add_right]
  linarith only [eq,a,b,l,mul_pos (mul_pos s.ap s.Tp) s.ρp]

theorem neighbor_score_lower (into : s.Cover) (hz : z ∈ s.good)
    (w : s.Wins q z) (hh : h ∈ s.S) :
    -2*s.a^2*s.Λ ≤ s.score (q*h) z := by
  linarith only [s.neighbor_score into hz w hh,w.2.1]

theorem neighbor_region (into : s.Cover) (hz : z ∈ s.good) (w : s.Wins q z) (hh : h ∈ s.S) :
    s.rotated (q*h) z ∈ s.region s.T := by
  rw [s.region_score]
  intro g hg
  have k := s.A_mul (s.neighbor_radius w hh) hg
  rw [show 2*s.T+s.T = 3*s.T by ring] at k
  rw [← s.score_mul]
  linarith only [w.2.2 _ k,s.neighbor_score into hz w hh]

theorem neighbor_mem (into : s.Cover) (w : s.Wins q z) (hh : h ∈ s.S) :
    q*h ∈ s.D := by
  exact s.into_D into (s.mono (by linarith only [s.Lp,s.Tp] : 2*s.T ≤ s.L+3*s.T)
    (s.neighbor_radius w hh))

end Orbit

end BabaiDiameter.LogLog.Bridge
