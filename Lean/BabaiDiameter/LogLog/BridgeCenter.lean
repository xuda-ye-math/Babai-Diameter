import BabaiDiameter.LogLog.BridgeOrbit

/-! The averaged center and short translated orbits. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Orbit
variable {G : Type} [Group G] {d : ℕ} (s : Orbit G d)

theorem p_diff : s.p-s.w =
    (s.S.card:ℝ)⁻¹ • ∑ h ∈ s.S, (s.U h s.w-s.w) := by
  rw [Finset.sum_sub_distrib,smul_sub,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ s.pos.ne']
  rfl

theorem p_close : ‖s.p-s.w‖ ≤ s.ρ := by
  rw [s.p_diff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr s.pos.le),inv_mul_le_iff₀ s.pos]
  apply (norm_sum_le _ _).trans
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul s.S
    (fun h => ‖s.U h s.w-s.w‖) s.ρ s.small

theorem w_inner (h : G) : 2*⟪s.w,s.U h s.w-s.w⟫ = -‖s.U h s.w-s.w‖^2 := by
  rw [inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,LinearIsometryEquiv.norm_map,
    real_inner_comm (s.U h s.w) s.w]
  ring

theorem p_angle : |⟪s.w,s.p-s.w⟫| ≤ s.ρ^2/2 := by
  have b (h : G) (hh : h ∈ s.S) : |⟪s.w,s.U h s.w-s.w⟫| ≤ s.ρ^2/2 := by
    rw [abs_le]
    constructor <;> linarith only [s.w_inner h,sq_nonneg s.ρ,
      sq_nonneg ‖s.U h s.w-s.w‖,pow_le_pow_left₀ (norm_nonneg _) (s.small h hh) 2]
  rw [s.p_diff,real_inner_smul_right,inner_sum,abs_mul,
    abs_of_nonneg (inv_nonneg.mpr s.pos.le),inv_mul_le_iff₀ s.pos]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul s.S
    (fun h => |⟪s.w,s.U h s.w-s.w⟫|) (s.ρ^2/2) b

theorem short {h : G} (hh : h ∈ s.S) : ‖s.U h s.w-s.p‖ ≤ 2*s.ρ := by
  have b := norm_sub_le_norm_sub_add_norm_sub (s.U h s.w) s.w s.p
  rw [norm_sub_rev s.w s.p] at b
  linarith only [b,s.small h hh,s.p_close]

theorem b_short {h : G} (hh : h ∈ s.S) : ‖s.b h‖ ≤ 3*s.ρ := by
  have b := norm_sub_le_norm_sub_add_norm_sub (s.U h s.p) (s.U h s.w) s.p
  rw [← map_sub,LinearIsometryEquiv.norm_map] at b
  unfold Orbit.b
  linarith only [b,s.p_close,s.short hh]

theorem S_in_T {h : G} (hh : h ∈ s.S) : h ∈ s.A s.T := by
  exact (s.b_short hh).trans (by linarith only [s.ρp,s.tiny])

theorem first_distance (g : G) {h k : G} (hh : h ∈ s.S) (hk : k ∈ s.S) :
    ‖s.U (g*h) s.w - s.U k s.w‖ ≤ ‖s.b g‖ + 4*s.ρ := by
  have a := norm_sub_le_norm_sub_add_norm_sub (s.U (g*h) s.w) (s.U g s.p) (s.U k s.w)
  have b := norm_sub_le_norm_sub_add_norm_sub (s.U g s.p) s.p (s.U k s.w)
  rw [s.U_mul,← map_sub,LinearIsometryEquiv.norm_map] at a
  rw [norm_sub_rev s.p (s.U k s.w)] at b
  rw [s.U_mul,Orbit.b]
  linarith only [a,b,s.short hh,s.short hk]

theorem second_distance (g : G) {h k l : G} (hh : h ∈ s.S) (hk : k ∈ s.S) (hl : l ∈ s.S) :
    ‖s.U (g*h*k) s.w - s.U (g*l) s.w‖ ≤ 3*s.ρ := by
  rw [mul_assoc,s.U_mul,s.U_mul g l,← map_sub,LinearIsometryEquiv.norm_map,s.U_mul]
  have a := norm_sub_le_norm_sub_add_norm_sub (s.U h (s.U k s.w)) (s.U h s.w) (s.U l s.w)
  have b := norm_sub_le_norm_sub_add_norm_sub (s.U h s.w) s.w (s.U l s.w)
  rw [← map_sub,LinearIsometryEquiv.norm_map] at a
  rw [norm_sub_rev s.w (s.U l s.w)] at b
  linarith only [a,b,s.small h hh,s.small k hk,s.small l hl]

end Orbit

end BabaiDiameter.LogLog.Bridge
