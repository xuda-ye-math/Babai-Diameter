import BabaiDiameter.LogLog.BridgeAnchorTerm

/-! Summing only over active labels gives a relative error on short displacements. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Frame
variable {G : Type} [Group G] [Fintype G] {d : ℕ} (s : Frame G d) {σ ε t : ℝ}

theorem term_total (into : s.orbit.Cover) (adm : s.Admissible σ ε t)
    (x : E d) (near : ‖x-s.w‖ ≤ s.N.T/4) :
    ‖∑ h, (s.term ε t h x - s.term ε t h s.w)‖ ≤
      s.D.card * (5*exp (-s.N.J*s.N.R/8)*‖x-s.w‖) := by
  have out (h : G) (_ : h ∈ (Finset.univ : Finset G)) (hd : h ∉ s.D) :
      s.term ε t h x - s.term ε t h s.w = 0 := by
    have ha : ¬(s.χ h x ≠ 0 ∨ s.χ h s.w ≠ 0) :=
      fun p => hd (s.label_mem into (s.active_near near p).2)
    push Not at ha
    rw [s.term_zero ε t ha.1, s.term_zero ε t ha.2, sub_self]
  rw [← Finset.sum_subset (Finset.subset_univ s.D) out]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun h _ => s.term_motion into adm h x near)).trans_eq
  rw [Finset.sum_const,nsmul_eq_mul]

theorem mass_control (into : s.orbit.Cover) :
    (s.D.card:ℝ) * (5*exp (-s.N.J*s.N.R/8)) ≤
      s.mass s.w * exp (-s.N.J*s.N.R/100) := by
  have c : (s.D.card:ℝ) = s.S.card * exp s.N.J := s.orbit.card_eq into
  have hp : 0 < (s.S.card:ℝ) := s.orbit.pos
  rw [c]
  apply le_trans _ (mul_le_mul_of_nonneg_right s.mass_lower (exp_nonneg _))
  apply le_trans _ (mul_le_mul_of_nonneg_left s.N.anchor_error (half_pos hp).le)
  exact le_of_eq (by ring)

theorem anchor_relative (into : s.orbit.Cover) (adm : s.Admissible σ ε t) (g : G)
    (near : ‖s.U g s.w-s.w‖ ≤ s.N.T/4) :
    ‖(s.U g (s.anchorPoint ε t) - s.anchorPoint ε t) -
      (s.B ε t 1 (s.U g s.w) - s.B ε t 1 s.w)‖ ≤
      exp (-s.N.J*s.N.R/100)*‖s.U g s.w-s.w‖ := by
  have b := s.term_total into adm _ near
  unfold term at b
  rw [Finset.sum_sub_distrib, s.anchor_sum, s.anchor_base, s.target_base, sub_self,
    smul_zero, sub_zero, norm_smul, Real.norm_of_nonneg s.mass_positive.le] at b
  rw [show (s.U g (s.anchorPoint ε t) - s.anchorPoint ε t) -
          (s.B ε t 1 (s.U g s.w) - s.B ε t 1 s.w) =
        s.U g (s.anchorPoint ε t) - s.target ε t (s.U g s.w) by unfold target; abel]
  apply le_of_mul_le_mul_left _ s.mass_positive
  apply b.trans
  rw [← mul_assoc (s.D.card:ℝ), ← mul_assoc (s.mass s.w)]
  exact mul_le_mul_of_nonneg_right (s.mass_control into) (norm_nonneg _)

end Frame

end BabaiDiameter.LogLog.Bridge
