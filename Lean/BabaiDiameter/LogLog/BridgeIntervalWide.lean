import BabaiDiameter.LogLog.BridgeDirectionStep

/-! Intertwining for displacements through the square of the path scale. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Scale
variable (N : Scale)

theorem square_T : N.R^2 ≤ N.T/4 := by
  have b := N.power_absorb (by linarith only [N.R_large] : 4 ≤ N.R) 2
  have c := b.trans (N.power_mono (by decide : 3 ≤ 1153))
  rw [N.power_eq 2] at c
  unfold T
  linarith only [c]

theorem square_derivative : 2 * (√N.J / N.power 1147) ≤ √N.J / N.power 1144 := by
  rw [← mul_div_assoc, div_le_div_iff₀ (N.power_pos _) (N.power_pos _)]
  have b := (N.power_absorb (by linarith only [N.R_large] : 2 ≤ N.R) 1144).trans
    (N.power_mono (by decide : 1145 ≤ 1147))
  linarith only [mul_le_mul_of_nonneg_left b (sqrt_nonneg N.J)]

end Scale

variable {G : Type} [Group G] [Fintype G] {d : ℕ} (s : Frame G d) {σ ε t : ℝ}

theorem Frame.derivative_near_square (into : s.orbit.Cover) (adm : s.Admissible σ ε t) (g : G)
    (hg : ‖s.U g s.w-s.w‖ ≤ s.N.R^2) :
    √(hs2 (fderiv ℝ (s.B ε t 1) s.w - fderiv ℝ (s.B ε t g) (s.U g s.w))) ≤
      √s.N.J / s.N.power 1144 := by
  let x := s.U g s.w
  have h : ‖s.w-x‖ ≤ s.N.power 2 := by rw [norm_sub_rev,s.N.power_eq]; exact hg
  have a : √(hs2 (fderiv ℝ (s.B ε t 1) s.w-fderiv ℝ (s.B ε t 1) x)) ≤
      √s.N.J / s.N.power 1147 := by
    apply (variation s adm s.w x).trans
    rw [← s.N.power_eq]
    apply (mul_le_mul_of_nonneg_left h (div_nonneg (sqrt_nonneg _) (s.N.power_pos _).le)).trans
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (s.N.power_pos _) (s.N.power_pos _),
      mul_assoc, s.N.power_mul]
  have gx : ‖x-s.U g s.w‖ ≤ s.N.T := by
    unfold x
    rw [sub_self, norm_zero]
    exact s.N.Tp.le
  have ox : ‖x-s.U 1 s.w‖ ≤ s.N.T := by
    rw [s.U_one]
    exact hg.trans (by linarith only [s.N.square_T,s.N.Tp])
  have b : √(hs2 (fderiv ℝ (s.B ε t 1) x-fderiv ℝ (s.B ε t g) x)) ≤
      √s.N.J / s.N.power 1147 :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans
      ((rotation s into adm 1 g x ox gx).trans (s.N.overlap_derivative.trans
        (div_le_div_of_nonneg_left (sqrt_nonneg _) (s.N.power_pos _)
          (s.N.power_mono (by decide : 1147 ≤ 1148)))))
  exact (hs2_triangle_double a b).trans s.N.square_derivative

theorem equivariant_derivative_square (into : s.orbit.Cover) (adm : s.Admissible σ ε t) (g : G)
    (hg : ‖s.U g s.w-s.w‖ ≤ s.N.R^2) :
    let D := fderiv ℝ (s.B ε t 1) s.w
    √(hs2 (D.comp (s.U g).toContinuousLinearMap -
      (s.U g).toContinuousLinearMap.comp D)) ≤ √s.N.J / s.N.R^1144 := by
  dsimp only
  rw [← s.B_derivative_translate adm g, ← ContinuousLinearMap.sub_comp, ← s.N.power_eq]
  apply le_trans _ (s.derivative_near_square into adm g hg)
  apply sqrt_le_sqrt
  apply (hs2_right _ _).trans
  exact mul_le_of_le_one_left (hs2_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (s.U_norm g))

end BabaiDiameter.LogLog.Bridge
