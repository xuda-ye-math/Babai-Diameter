import BabaiDiameter.LogLog.BridgeAnchorWeights

/-! The weighted anchor and its exact transport under the group action. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Frame
variable {G : Type} [Group G] [Fintype G] {d : ℕ} (s : Frame G d) {σ ε t : ℝ}

def weighted (ε t : ℝ) (x : E d) := ∑ h, s.χ h x • s.B ε t h x

def anchorPoint (ε t : ℝ) := (s.mass s.w)⁻¹ • s.weighted ε t s.w

theorem weighted_translate (ε t : ℝ) (g : G) (x : E d) :
    s.weighted ε t (s.U g x) = s.U g (s.weighted ε t x) := by
  unfold weighted
  rw [map_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
  change s.U g _ = s.χ (g*h) (s.U g x) • s.B ε t (g*h) (s.U g x)
  rw [s.χ_translate,s.B_translate,LinearIsometryEquiv.map_smul]

theorem anchor_sum (ε t : ℝ) (g : G) (z : E d) :
    ∑ h, s.χ h (s.U g s.w) • (s.B ε t h (s.U g s.w) - z) =
      s.mass s.w • (s.U g (s.anchorPoint ε t)-z) := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  change s.weighted ε t (s.U g s.w) - s.mass (s.U g s.w) • z = _
  rw [s.mass_translate, s.weighted_translate, anchorPoint, LinearIsometryEquiv.map_smul,
    smul_inv_smul₀ s.mass_positive.ne']

theorem anchor_base (ε t : ℝ) (z : E d) :
    ∑ h, s.χ h s.w • (s.B ε t h s.w - z) =
      s.mass s.w • (s.anchorPoint ε t-z) := by
  simpa only [s.U_one] using s.anchor_sum ε t 1 z

theorem anchor_deviation (into : s.orbit.Cover) (adm : s.Admissible σ ε t) :
    ‖s.anchorPoint ε t-s.B ε t 1 s.w‖ ≤ exp (-s.N.J*s.N.R/8) := by
  have h (i : G) : ‖s.χ i s.w • (s.B ε t i s.w - s.B ε t 1 s.w)‖ ≤
      s.χ i s.w * exp (-s.N.J*s.N.R/8) := by
    by_cases hz : s.χ i s.w = 0
    · simp only [hz, zero_smul, norm_zero, zero_mul, le_refl]
    rw [norm_smul, Real.norm_of_nonneg (s.χ_nonneg i s.w)]
    refine mul_le_mul_of_nonneg_left ?_ (s.χ_nonneg i s.w)
    have a : ‖s.w-s.U i s.w‖ ≤ s.N.T := (s.χ_support hz).trans (half_le_self s.N.Tp.le)
    have b : ‖s.w-s.U 1 s.w‖ ≤ s.N.T := by rw [s.U_one,sub_self,norm_zero]; exact s.N.Tp.le
    exact (le_add_of_nonneg_right (sqrt_nonneg _)).trans (rotation s into adm i 1 s.w a b)
  apply le_of_mul_le_mul_left _ s.mass_positive
  rw [← Real.norm_of_nonneg s.mass_positive.le, ← norm_smul, ← s.anchor_base]
  apply (norm_sum_le _ _).trans
  rw [Real.norm_of_nonneg s.mass_positive.le, mass, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => h i

theorem anchor_move (into : s.orbit.Cover) (adm : s.Admissible σ ε t) :
    ‖s.anchorPoint ε t - s.w‖ ≤ s.N.power 1152 := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (s.B ε t 1 s.w) _).trans
  have e := (s.anchor_deviation into adm).trans s.N.overlap_radius
  rw [s.B_one] at e ⊢
  exact (add_le_add e (s.B_close adm)).trans_eq (add_halves _)

end Frame

end BabaiDiameter.LogLog.Bridge
