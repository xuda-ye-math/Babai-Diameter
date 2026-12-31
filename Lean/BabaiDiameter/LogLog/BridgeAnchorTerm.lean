import BabaiDiameter.LogLog.BridgeAnchorLocal

/-! Variation of each weighted discrepancy, centered at the anchor. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

private theorem cutoff_motion {d : ℕ} {a b r m : ℝ} {u v : E d}
    (a1 : |a| ≤ 1) (ab : |a-b| ≤ 2*m) (uv : ‖u-v‖ ≤ r*m) (v2 : ‖v‖ ≤ 2*r) :
    ‖a • u - b • v‖ ≤ 5*r*m := by
  rw [show a • u-b • v = a • (u-v)+(a-b) • v by rw [smul_sub,sub_smul]; abel]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have p := (mul_le_of_le_one_left (norm_nonneg (u-v)) a1).trans uv
  have q := mul_le_mul ab v2 (norm_nonneg _) ((abs_nonneg _).trans ab)
  linarith only [p,q]

namespace Frame
variable {G : Type} [Group G] [Fintype G] {d : ℕ} (s : Frame G d) {σ ε t : ℝ}

def target (ε t : ℝ) (x : E d) :=
  s.B ε t 1 x + (s.anchorPoint ε t - s.B ε t 1 s.w)

def term (ε t : ℝ) (h : G) (x : E d) :=
  s.χ h x • (s.B ε t h x - s.target ε t x)

theorem target_base (ε t : ℝ) : s.target ε t s.w = s.anchorPoint ε t := add_sub_cancel _ _

theorem term_zero (ε t : ℝ) {h : G} {x : E d} (hx : s.χ h x = 0) :
    s.term ε t h x = 0 := by rw [term,hx,zero_smul]

theorem term_motion (into : s.orbit.Cover) (adm : s.Admissible σ ε t) (h : G)
    (x : E d) (near : ‖x-s.w‖ ≤ s.N.T/4) :
    ‖s.term ε t h x - s.term ε t h s.w‖ ≤ 5*exp (-s.N.J*s.N.R/8)*‖x-s.w‖ := by
  by_cases active : s.χ h x ≠ 0 ∨ s.χ h s.w ≠ 0
  · obtain ⟨xh,wh⟩ := s.active_near near active
    unfold term
    apply cutoff_motion (by rw [abs_of_nonneg (s.χ_nonneg h x)]; exact s.χ_le h x)
      (s.χ_dist h x s.w)
    · rw [target,target,← sub_sub,← sub_sub,sub_sub_sub_cancel_right]
      exact s.discrepancy_motion into adm h x near xh wh
    · rw [s.target_base]
      apply (norm_sub_le_norm_sub_add_norm_sub _ (s.B ε t 1 s.w) _).trans
      rw [norm_sub_rev (s.B ε t 1 s.w),two_mul]
      refine add_le_add ?_ (s.anchor_deviation into adm)
      have b : ‖s.w-s.U 1 s.w‖ ≤ s.N.T := by rw [s.U_one,sub_self,norm_zero]; exact s.N.Tp.le
      exact (le_add_of_nonneg_right (sqrt_nonneg _)).trans (rotation s into adm h 1 s.w wh b)
  · push Not at active
    rw [s.term_zero ε t active.1, s.term_zero ε t active.2, sub_self, norm_zero]
    positivity

end Frame

end BabaiDiameter.LogLog.Bridge
