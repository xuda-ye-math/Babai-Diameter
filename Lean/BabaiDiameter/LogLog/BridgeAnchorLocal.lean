import BabaiDiameter.LogLog.BridgeAnchorPoint

/-! On an active label the two charts are close along the full segment. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Frame
variable {G : Type} [Group G] [Fintype G] {d : ℕ} (s : Frame G d) {σ ε t : ℝ}

omit [Fintype G] in
theorem active_near {x : E d} {h : G} (near : ‖x-s.w‖ ≤ s.N.T/4)
    (active : s.χ h x ≠ 0 ∨ s.χ h s.w ≠ 0) :
    ‖x-s.U h s.w‖ ≤ s.N.T ∧ ‖s.w-s.U h s.w‖ ≤ s.N.T := by
  rcases active with hx|hw
  · have a := s.χ_support hx
    refine ⟨a.trans (half_le_self s.N.Tp.le),
      (norm_sub_le_norm_sub_add_norm_sub _ x _).trans ?_⟩
    rw [norm_sub_rev s.w x]
    linarith only [a,near,s.N.Tp]
  · have a := s.χ_support hw
    refine ⟨(norm_sub_le_norm_sub_add_norm_sub _ s.w _).trans ?_,
      a.trans (half_le_self s.N.Tp.le)⟩
    linarith only [a,near,s.N.Tp]

omit [Fintype G] in
theorem label_mem (into : s.orbit.Cover) {h : G} (wh : ‖s.w-s.U h s.w‖ ≤ s.N.T) :
    h ∈ s.D := by
  have o : ‖s.w-s.U 1 s.w‖ ≤ s.N.T := by rw [s.U_one,sub_self,norm_zero]; exact s.N.Tp.le
  have a := s.orbit.nearby_label (g:=1) (h:=h) (x:=s.w) o wh
  rw [inv_one,one_mul] at a
  exact s.orbit.into_D into (s.orbit.mono (le_add_of_nonneg_left s.N.Lp.le) a)

theorem discrepancy_motion (into : s.orbit.Cover) (adm : s.Admissible σ ε t)
    (h : G) (x : E d) (near : ‖x-s.w‖ ≤ s.N.T/4)
    (xh : ‖x-s.U h s.w‖ ≤ s.N.T) (wh : ‖s.w-s.U h s.w‖ ≤ s.N.T) :
    ‖(s.B ε t h x-s.B ε t 1 x)-(s.B ε t h s.w-s.B ε t 1 s.w)‖ ≤
      exp (-s.N.J*s.N.R/8)*‖x-s.w‖ := by
  let C := Metric.closedBall (s.U h s.w) s.N.T ∩ Metric.closedBall s.w s.N.T
  let L := fun y => fderiv ℝ (s.B ε t h) y - fderiv ℝ (s.B ε t 1) y
  have cv : Convex ℝ C := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have hc : s.w ∈ C := ⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact wh),
    Metric.mem_closedBall_self s.N.Tp.le⟩
  have xc : x ∈ C := by
    simp only [C,mem_inter_iff,Metric.mem_closedBall,dist_eq_norm]
    exact ⟨xh, by linarith only [near,s.N.Tp]⟩
  have bound (y : E d) (hy : y ∈ C) : ‖L y‖ ≤ exp (-s.N.J*s.N.R/8) := by
    simp only [C,mem_inter_iff,Metric.mem_closedBall,dist_eq_norm] at hy
    have k := rotation s into adm h 1 y hy.1 (by rw [s.U_one]; exact hy.2)
    apply (norm_le_sqrt_hs2 (L y)).trans
    exact (le_add_of_nonneg_left (norm_nonneg (s.B ε t h y-s.B ε t 1 y))).trans k
  change ‖(s.B ε t h - s.B ε t 1) x - (s.B ε t h - s.B ε t 1) s.w‖ ≤ _
  exact cv.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := s.B ε t h - s.B ε t 1) (f' := L)
    (fun y _ => ((s.B_derivative adm h y).sub (s.B_derivative adm 1 y)).hasFDerivWithinAt)
    bound hc xc

end Frame

end BabaiDiameter.LogLog.Bridge
