import BabaiDiameter.LogLog.BridgeAnchorRelative

/-! An equivariant choice of anchor on the orbit, without extending beyond it. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {G : Type} [Group G] [Fintype G] {d : ℕ} (s : Frame G d) {σ ε t : ℝ}

theorem Frame.anchor_lipschitz (into : s.orbit.Cover) (adm : s.Admissible σ ε t) (g : G) :
    ‖s.U g (s.anchorPoint ε t) - s.anchorPoint ε t‖ ≤
      (1+ε*s.N.ξ+exp (-9*log s.N.R/10))*‖s.U g s.w-s.w‖ := by
  let p := s.anchorPoint ε t
  by_cases near : ‖s.U g s.w-s.w‖ ≤ s.N.T/4
  · let y := s.B ε t 1 (s.U g s.w) - s.B ε t 1 s.w
    have e : ‖(s.U g p-p)-y‖ ≤ exp (-9*log s.N.R/10)*‖s.U g s.w-s.w‖ :=
      (s.anchor_relative into adm g near).trans
        (mul_le_mul_of_nonneg_right s.N.anchor_small (norm_nonneg _))
    have b : ‖y‖ ≤ (1+ε*s.N.ξ)*‖s.U g s.w-s.w‖ :=
      s.B_lipschitz adm 1 _ _
    have h := norm_add_le (s.U g p-p-y) y
    rw [sub_add_cancel] at h
    rw [add_mul, add_comm _ (exp _ * _)]
    exact h.trans (add_le_add e b)
  · have e : 2*s.N.power 1152 ≤ exp (-9*log s.N.R/10)*‖s.U g s.w-s.w‖ :=
      s.N.anchor_far.trans (mul_le_mul_of_nonneg_left (not_le.mp near).le (exp_nonneg _))
    have ap : ‖p-s.w‖ ≤ s.N.power 1152 := s.anchor_move into adm
    have b : ‖s.U g p-s.U g s.w‖ ≤ s.N.power 1152 := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
      exact ap
    have c := norm_sub_le_norm_sub_add_norm_sub (s.U g p) (s.U g s.w) p
    have k := norm_sub_le_norm_sub_add_norm_sub (s.U g s.w) s.w p
    rw [norm_sub_rev s.w p] at k
    change ‖s.U g p-p‖ ≤ _
    linarith only [c,k,e,ap,b,
      mul_nonneg (mul_nonneg adm.1.ep.le s.N.ξp.le) (norm_nonneg (s.U g s.w-s.w))]

end BabaiDiameter.LogLog.Bridge
