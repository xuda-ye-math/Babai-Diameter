import BabaiDiameter.LogLog.BridgeConjugate

/-! Two nearby orbit centers give intermediate hulls in common
orthogonal coordinates. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Orbit
variable {G : Type} [Group G] {d : ℕ} (s : Orbit G d)

theorem relative_action (g h : G) (x : E d) :
    s.U (g⁻¹*h) x = (s.U g).symm (s.U h x) := by
  apply (s.U g).injective
  rw [← s.U_mul,mul_inv_cancel_left,LinearIsometryEquiv.apply_symm_apply]

theorem relative_inverse (g h : G) (x : E d) :
    (s.U (g⁻¹*h)).symm ((s.U g).symm x) = (s.U h).symm x := by
  apply (s.U (g⁻¹*h)).injective
  rw [LinearIsometryEquiv.apply_symm_apply,s.relative_action,
    LinearIsometryEquiv.apply_symm_apply]

theorem b_inv (g : G) : ‖s.b g⁻¹‖ = ‖s.b g‖ := by
  rw [← (s.U g).norm_map (s.b g⁻¹),b,map_sub,← s.U_mul,mul_inv_cancel,s.U_one,norm_sub_rev]
  rfl

theorem nearby_label {x : E d} {g h : G} (hg : ‖x-s.U g s.w‖ ≤ s.T)
    (hh : ‖x-s.U h s.w‖ ≤ s.T) :
    g⁻¹*h ∈ s.A (3*s.T) := by
  have a (k : G) (hk : ‖x-s.U k s.w‖ ≤ s.T) : ‖s.U k s.p-x‖ ≤ s.ρ+s.T := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (s.U k s.w) _).trans
    rw [← map_sub,LinearIsometryEquiv.norm_map,norm_sub_rev (s.U k s.w) x]
    exact add_le_add s.p_close hk
  change ‖s.b (g⁻¹*h)‖ ≤ 3*s.T
  rw [b,← (s.U g).norm_map (s.U (g⁻¹*h) s.p-s.p),map_sub,← s.U_mul,mul_inv_cancel_left]
  apply (norm_sub_le_norm_sub_add_norm_sub _ x _).trans
  rw [norm_sub_rev x]
  linarith only [a h hh,a g hg,s.tiny,s.ρp]

theorem translated_hull {r q : ℝ} {l : G} (hl : l ∈ s.A q) :
    s.U l '' s.hull r ⊆ s.hull (q+r) := by
  have cv : Convex ℝ (s.U l ⁻¹' s.hull (q+r)) :=
    (show Convex ℝ (s.hull (q+r)) from convex_convexHull _ _).linear_preimage
      (s.U l).toLinearEquiv.toLinearMap
  apply image_subset_iff.mpr
  apply s.hull_min cv
  intro k hk
  change s.U l (s.U k s.p) ∈ s.hull (q+r)
  rw [← s.U_mul]
  exact s.hull_gen (s.A_mul hl hk)

end Orbit

namespace Frame
variable {G : Type} [Group G] [Fintype G] {d : ℕ} (s : Frame G d)

theorem intermediate_relative {l : G} (hl : l ∈ s.orbit.A (3*s.N.T)) :
    s.Intermediate (s.K.rotate (s.U l)) := by
  constructor
  · apply s.orbit.hull_min (s.K.rotate (s.U l)).convex
    intro g hg
    have inv : l⁻¹ ∈ s.orbit.A (3*s.N.T) := by
      change ‖s.orbit.b l⁻¹‖ ≤ _
      rw [s.orbit.b_inv]
      exact hl
    have k := s.orbit.mono (by linarith only [s.N.length] : 3*s.N.T+s.N.L/2 ≤ s.N.L)
      (s.orbit.A_mul inv hg)
    refine ⟨_,s.orbit.hull_gen k,?_⟩
    change s.orbit.U l (s.orbit.U (l⁻¹*g) s.orbit.p) = _
    rw [← s.orbit.U_mul,mul_inv_cancel_left]
  · rw [add_comm s.N.L]
    exact s.orbit.translated_hull hl

theorem V_relative (g h : G) (c : ℝ) (x : E d) :
    (s.U g).symm ((s.K.rotate (s.U h)).V c x) =
      (s.K.rotate (s.U (g⁻¹*h))).V c ((s.U g).symm x) := by
  rw [s.K.V_pullback,s.K.V_pullback]
  change (s.orbit.U g).symm (s.orbit.U h _) = s.orbit.U (g⁻¹*h)
    (s.K.V c ((s.orbit.U (g⁻¹*h)).symm ((s.orbit.U g).symm x)))
  rw [s.orbit.relative_inverse,s.orbit.relative_action]
  rfl

end Frame

end BabaiDiameter.LogLog.Bridge
