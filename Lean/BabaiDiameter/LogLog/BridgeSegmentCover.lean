import BabaiDiameter.LogLog.BridgeSegmentList

/-! Transfer the original small-set and covering assumptions to any intermediate anchor. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Scale
variable (N : Scale)

theorem cover_room : N.L + 5*N.T + 4*N.ρ ≤ N.R^1154 := by
  have b : 2*√N.R ≤ N.R := by
    have h := mul_le_mul_of_nonneg_right (by linarith only [N.sqrt_large] : 2 ≤ √N.R)
      (sqrt_nonneg N.R)
    rwa [←sq (√N.R),sq_sqrt N.Rp.le] at h
  have g : 2*N.L ≤ N.R^1154 := by
    rw [L,mul_left_comm,T,← N.power_eq 1154]
    exact (mul_le_mul_of_nonneg_left b (N.power_pos _).le).trans_eq (N.power_R _)
  linarith only [N.length,N.tiny,g]

theorem small_room : N.R^(0.001:ℝ) * N.R^1134 ≤ N.ρ := by
  apply (mul_le_mul_of_nonneg_right (Strip.lip_one N) (pow_nonneg N.Rp.le _)).trans_eq
  rw [mul_comm,← pow_succ,ρ,N.power_eq]

end Scale

namespace Orbit
variable {G : Type} [Group G] {d : ℕ} (s : Orbit G d)

theorem displacement_shift (g : G) (x y : E d) :
    ‖s.U g x-x‖ ≤ ‖s.U g y-y‖ + 2*‖x-y‖ := by
  have a := norm_sub_le_norm_sub_add_norm_sub (s.U g x) (s.U g y) x
  have b := norm_sub_le_norm_sub_add_norm_sub (s.U g y) y x
  rw [← map_sub,LinearIsometryEquiv.norm_map] at a
  rw [norm_sub_rev y] at b
  linarith only [a,b]

theorem displacement_mul (g h : G) :
    ‖s.U (g*h) s.w-s.w‖ ≤ ‖s.U g s.w-s.w‖ + ‖s.U h s.w-s.w‖ := by
  rw [s.U_mul]
  have b := norm_sub_le_norm_sub_add_norm_sub
    (s.U g (s.U h s.w)) (s.U g s.w) s.w
  rw [← map_sub,LinearIsometryEquiv.norm_map,add_comm] at b
  exact b

theorem triple_shift (v : E d) {g h k : G} (hg : g ∈ s.A (s.L+3*s.T))
    (hh : h ∈ s.S) (hk : k ∈ s.S) :
    ‖s.U (g*h*k) v-v‖ ≤ s.L+3*s.T+4*s.ρ+2*‖s.w-v‖ := by
  have a := s.displacement_shift g s.w s.p
  rw [norm_sub_rev s.w] at a
  change ‖s.U g s.p-s.p‖ ≤ s.L+3*s.T at hg
  have b := s.displacement_shift (g*h*k) v s.w
  rw [norm_sub_rev v] at b
  linarith only [a,b,hg,s.displacement_mul g h,s.displacement_mul (g*h) k,s.p_close,
    s.small h hh,s.small k hk]

end Orbit

variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v w : E d} {L : List (Step G d)}

omit [Fintype G] in
theorem Frame.covers (s : Frame G d) (v : E d)
    (near : ‖s.w-v‖ ≤ s.N.R^1153)
    (cover : ∀ h, ‖s.U h v-v‖ ≤ s.N.R^1154 → h ∈ s.D) :
    s.orbit.Cover := by
  intro g hg h hh k hk
  apply cover
  apply (s.orbit.triple_shift v hg hh hk).trans
  change s.N.L+3*s.N.T+4*s.N.ρ+2*‖s.w-v‖ ≤ _
  rw [← s.N.T_eq] at near
  linarith only [near,s.N.cover_room]

theorem Path.small (p : Path N U v w L) (budget : pathCost L ≤ N.allowance)
    {S : Finset G} (small : ∀ h ∈ S, ‖U h v-v‖ ≤ N.R^1134) :
    ∀ h ∈ S, ‖U h w-w‖ ≤ N.ρ := by
  intro h hh
  exact (p.displacement_le budget h).trans ((mul_le_mul_of_nonneg_left
    (small h hh) (rpow_nonneg N.Rp.le _)).trans N.small_room)

end BabaiDiameter.LogLog.Bridge
